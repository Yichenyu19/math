"""Parallel topological build; never read prior Greaves oleans from a workspace."""
import os,sys,subprocess,pathlib,re,concurrent.futures as cf
from pathlib import Path
targetdir=Path(sys.argv[1]); mods=sys.argv[2:]
g={m:{n for n in re.findall(r'^import ((?:Greaves|Dyadic)\w+)',Path(m+'.lean').read_text(),re.M) if n in mods} for m in mods}
def compile_mod(m):
 cmd=['elan','run','leanprover/lean4:v4.34.1','lean','-o',str(targetdir/(m+'.olean')),m+'.lean']
 p=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 return p.returncode,'$ '+' '.join(cmd)+'\n'+p.stdout+'exit code = '+str(p.returncode)+'\n'
jobs=int(os.environ.get('BUILD_JOBS',2))
assert 1<=jobs<=6
finished=set(); remaining=mods[:]; running={}; failed=set()
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
 while remaining or running:
  for m in remaining[:]:
   if g[m]&failed:
    failed.add(m); remaining.remove(m)
    print('Skipped downstream of unsuccessful module:',m,flush=True)
   if len(running)>=jobs: break
   if g[m]<=finished:
    running[pool.submit(compile_mod,m)]=m; remaining.remove(m)
  if not running:
   if remaining:
    if failed: break
    raise RuntimeError('Circular import? '+repr(remaining))
   break
  for fut in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
   mod=running.pop(fut)
   code,msg=fut.result()
   print(msg,end='',flush=True)
   if code: failed.add(mod)
   else: finished.add(mod)
if failed: raise SystemExit('Unsuccessful modules: '+','.join(sorted(failed)))
assert set(mods)==finished
