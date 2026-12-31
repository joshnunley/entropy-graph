"""Compile the modules in import order and print their reports in the order of modules.txt.

Set CHECK_JOBS to compile several independent modules at once.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
from subprocess import PIPE, STDOUT, run
import sys

compiler, out = sys.argv[1], Path(sys.argv[2])
names = Path("modules.txt").read_text().splitlines()
needs = {n: {m+".lean" for m in re.findall(r"^import (\S+)$", Path(n).read_text(), re.M)} & set(names)
         for n in names}


def build(name):
    target = out/(name.removesuffix(".lean")+".olean")
    result = run([compiler, "-DwarningAsError=true", "-o", str(target), name],
                 stdout=PIPE, stderr=STDOUT, text=True)
    (out/(name+".log")).write_text(result.stdout)
    return name, result


done, shown, active = {}, 0, {}
limit = int(os.environ.get("CHECK_JOBS", "1"))
with ThreadPoolExecutor(limit) as pool:
    while shown < len(names):
        for name in names:
            if len(active) < limit and name not in done and name not in active.values() \
                    and needs[name] <= done.keys():
                active[pool.submit(build, name)] = name
        if not active:
            sys.exit("Cyclic or missing import")
        for job in wait(active, return_when=FIRST_COMPLETED)[0]:
            name, result = job.result()
            del active[job]
            if result.returncode:
                sys.exit(f"Checking {name}\n{result.stdout}")
            done[name] = result.stdout
        while shown < len(names) and names[shown] in done:
            print("Checking "+names[shown]+"\n"+done[names[shown]], end="", flush=True)
            shown += 1
