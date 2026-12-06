from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent.parent
# Fresh interval checks for the tighter final constants, rather than parsing decimals.
import mpmath as mp
mp.mp.dps=80;mp.iv.dps=75;iv=mp.iv
ct=iv.log(4+iv.e)/iv.log(2)-iv.e/(4+iv.e)/iv.log(2)
ci=ct+(1+iv.log(6)+(iv.mpf(6)/5)*iv.mpf('1.568956'))/iv.log(2)
cd=ct+(1+iv.log(iv.mpf(27)/4)+(iv.mpf(6)/5)*iv.mpf('1.568956'))/iv.log(2)
assert mp.mpf(ci.b)<mp.mpf('8.9083') and mp.mpf(cd.b)<mp.mpf('9.0782')
normal=json.loads((ROOT/'audit/normalizer.json').read_text());assert mp.mpf(normal['rows'][0]['Z_upper'][1])<mp.mpf('.720708')
k=json.loads((ROOT/'audit/kernel_certificate.json').read_text());assert mp.mpf(k['mixing_m2_upper'][1])<mp.mpf('1.568912');assert mp.mpf(k['real_m_1_5_lower'][0])>mp.mpf('1.6043919')
af=json.loads((ROOT/'audit/antichain_flow.json').read_text());assert af['cases']==195
checks=json.loads((ROOT/'audit/checks.json').read_text());assert sum(row['antichains'] for row in checks['antichains'][:5])==7773
mass=iv.mpf(961)/1024
h=-mass*iv.log(mass)/iv.log(2)+iv.mpf(630)/1024
rhs=(iv.mpf(49103)/10000)*(iv.mpf(7)/32)+iv.log(iv.mpf(720827)/1000000)/iv.log(2)
gap=h-rhs
assert mp.mpf(gap.a)>mp.mpf('0.09935')
summary={'offset_gap_interval':str(gap),'status':'PASS','CI_interval':str(ci),'CD_interval':str(cd),'normalizer_upper':normal['rows'][0]['Z_upper'],'antichains_dimensions_1_to_5':7773,'exact_integer_max_flows':195,'scope':'finite checks, analytic-tail interval certificates; Lean separate'}
(ROOT/'audit/verification.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
