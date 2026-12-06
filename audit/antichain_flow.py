"""Exact maximum-weight antichains by integer weighted Dilworth/max-flow.

Replacing a vertex of integer weight w by w incomparable copies reduces
weighted antichains to ordinary Dilworth. Capacitated bipartite matching
implements the resulting clone graph without constructing the clones.
"""
import json
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow
rows=[]
for M in range(1,11):
    N=1<<M;src=2*N;sink=src+1;left=[];right=[]
    for x in range(N):
        remaining=(N-1)^x;s=remaining
        while s:
            left.append(x);right.append(N+(x|s));s=(s-1)&remaining
    for a,b in [(1,1),(2,1),(3,1)]:
        # P(Y_j agrees with x_j)=a/(a+b), rho=(a-b)/(a+b).
        total=(a+b)**M
        for k in range(M+1):
            x=(1<<k)-1
            weights=np.array([a**(M-bin(x^y).count('1'))*b**bin(x^y).count('1') for y in range(N)],dtype=np.int64)
            rr=left+[src]*N+list(range(N,2*N));cc=right+list(range(N))+[sink]*N
            cap=[total+1]*len(left)+weights.tolist()+weights.tolist()
            graph=coo_matrix((np.array(cap,dtype=np.int64),(rr,cc)),shape=(2*N+2,2*N+2)).tocsr()
            flow=maximum_flow(graph,src,sink,method='dinic').flow_value
            max_ac=total-int(flow)
            rank=[sum(int(weights[y]) for y in range(N) if bin(y).count('1')==j) for j in range(M+1)]
            assert max_ac==max(rank),(M,a,b,k,max_ac,max(rank))
            rows.append({'M':M,'rho':f'{a-b}/{a+b}','x_weight':k,'antichain_max_numerator':max_ac,'denominator':total,'max_rank_numerator':max(rank)})
    print('M',M,'exact maximum antichain searches passed',flush=True)
Path(__file__).with_suffix('.json').write_text(json.dumps({'cases':len(rows),'method':'integer max-flow/weighted Dilworth; all antichains optimized','rows':rows},indent=2)+'\n')
