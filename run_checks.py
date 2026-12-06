#!/usr/bin/env python3
"""Run every exact-arithmetic and interval check and write the logs to audit/."""
import os, sys, subprocess, json, hashlib, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
def run(args,name):
 t=time.monotonic()
 with (ROOT/'audit'/name).open('w') as log:subprocess.run([sys.executable,'-u']+args,cwd=ROOT,env=os.environ,stdout=log,stderr=subprocess.STDOUT,check=True)
 print('PASS',name,round(time.monotonic()-t,2),flush=True)
run(['-c',"import sys;sys.path.insert(0,'audit');import check;c=check;c.rational_checks();c.constants();c.exhaustive_boolean();c.antichains();c.families()"],'finite_checks_run.log')
for name in ['antichain_flow','identities','normalizer','kernel_certificate','extra']:run(['audit/'+name+'.py'],name+'_run.log')
run(['audit/final_constants.py'],'final_constants_run.log')
