#!/usr/bin/env python3
"""Portable pinned Lean build, per-theorem axiom audit and kernel replay."""
import argparse, os, re, shutil, subprocess, json, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--lean',default=os.environ.get('LEAN_BIN',shutil.which('lean')));p.add_argument('--mathlib-root',default=os.environ.get('MATHLIB_ROOT'));a=p.parse_args()
if not a.lean or not a.mathlib_root:p.error('provide --lean PATH and --mathlib-root PATH (or LEAN_BIN and MATHLIB_ROOT)')
lean=Path(a.lean).resolve();lib=Path(a.mathlib_root).resolve();packages=lib/'.lake/packages'
paths=[ROOT,lib/'.lake/build/lib/lean']+sorted(packages.glob('*/.lake/build/lib/lean'))
env=os.environ.copy();env['PATH']=str(lean.parent)+os.pathsep+env.get('PATH','');env.update(LEAN_PATH=os.pathsep.join(str(x) for x in paths if x.is_dir()),LEAN_NUM_THREADS='1')
def run(cmd,log):
 t=time.monotonic();r=subprocess.run(list(map(str,cmd)),cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (ROOT/log).write_text('Command: '+' '.join(map(str,cmd))+'\n'+r.stdout+'\nExit: '+str(r.returncode)+'\n');print(log,r.returncode,round(time.monotonic()-t,2),flush=True)
 if r.returncode:raise RuntimeError(r.stdout)
 return r.stdout
version=run([lean,'--version'],'version.log');assert '4.33.1' in version,version
# Pin by actual Mathlib source commit, not the umbrella project commit.
mathlib=packages/'mathlib' if (packages/'mathlib').is_dir() else lib
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=mathlib,text=True).strip()
assert commit=='0df444a360eaa60ab8c11dca51a86af692955474',commit
rows=[]
for name in ['FEILemmas_Verified','FEI_69103_Certified_And_Counterexamples']:
 src=ROOT/(name+'.lean');s=src.read_text();assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
 count=len(re.findall(r'^(?:private )?(?:theorem|lemma) \w+',s,re.M))
 out=run([lean,'-j1','-M4096','-DwarningAsError=true','-o',ROOT/(name+'.olean'),src],name+'.compile.log')
 reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
 assert len(reports)==count,(len(reports),count)
 for _,ax in reports:assert set(re.findall(r'[A-Za-z][A-Za-z0-9_.]*',ax))<={'propext','Classical.choice','Quot.sound'}
 out=run([lean.parent/'leanchecker','-v',name],name+'.kernel.log');assert 'replaying '+name in out
 rows.append({'module':name,'theorems':count,'axiom_reports':len(reports),'kernel_replay':'PASS'})
assert sum(x['theorems'] for x in rows)==57
(ROOT/'verification.json').write_text(json.dumps({'status':'PASS','lean':version.strip(),'mathlib_commit':commit,'modules':rows},indent=2)+'\n')
print('PASS: 57 theorems, zero proof holes, both kernel replays',flush=True)
