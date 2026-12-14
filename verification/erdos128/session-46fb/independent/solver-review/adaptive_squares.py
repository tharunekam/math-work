"""Unchanged integer-square RLT with a narrowly bounded extra-round gate.

Session sess-20261214-0605-46fb. Standard24 rounds; permit12 additional
rounds only if the bound after round24 is <= 0.0402. No new square family,
no row normalization, and unchanged recursive_sos.exact_sos reconstruction.
"""
import json
import recursive_sos as s

r,c,np=s.r,s.c,s.np
n=c.n
ii,jj=np.triu_indices(n)
BASE_ROUNDS=24
MAX_ROUNDS=36
EXTENSION_THRESHOLD=0.0402
RULE={'base_rounds':BASE_ROUNDS,'max_rounds':MAX_ROUNDS,
      'extension_threshold':'201/5000','batch_size':6,
      'square_scales':[1,2,3,4,6,8]}


def adaptive_rlt(e,xs):
    old=s.base_rlt(e,xs)
    if old is None:return None
    ub,candidates,ids,res=old
    normals=np.vstack((np.eye(n,dtype=int),np.asarray([
        np.asarray(a,dtype=float)-float(b) for a,b in e.bounds])))
    prows=np.asarray([s.product(normals[i],normals[j]) for i,j in ids])
    halves=np.asarray([q for _,_,q in candidates])
    squares,seen=[],set()
    rounds=0;extended=False;bound24=None
    for iteration in range(MAX_ROUNDS):
        if ub < .040000002:break
        if iteration==BASE_ROUNDS:
            bound24=float(ub)
            if ub > EXTENSION_THRESHOLD:break
            extended=True
        Y=np.zeros((n,n));Y[ii,jj]=res.x[:-1];Y[jj,ii]=Y[ii,jj]
        added=0
        for a,_ in r.negative_cuts(Y):
            key=tuple(map(int,a))
            if key not in seen:
                seen.add(key);squares.append(key);added+=1
            if added>=6:break
        if not added:break
        rows=np.vstack((prows,np.asarray([s.product(a,a) for a in squares])))
        model=np.vstack((np.c_[-rows,np.zeros(len(rows))],
                         np.c_[-halves,np.ones(len(halves))]))
        res=c.linprog(np.r_[np.zeros(len(ii)),-1],A_ub=c.csr_matrix(model),
                      b_ub=np.zeros(len(model)),
                      A_eq=[np.r_[np.asarray(s.product([1]*n,[1]*n)),0]],b_eq=[1],
                      bounds=[(0,None)]*len(ii)+[(None,None)],method='highs')
        if not res.success:
            raise RuntimeError('adaptive-square relaxation: '+res.message)
        ub=-res.fun;rounds=iteration+1
    if rounds==BASE_ROUNDS and bound24 is None:bound24=float(ub)
    adaptive_rlt.last={'rounds':rounds,'squares':len(squares),'extended':extended,
                       'bound_after24':bound24,'initial_bound':float(old[0]),
                       'final_bound':float(ub)}
    print(json.dumps(dict(phase='adaptive_square_separation',**adaptive_rlt.last)),flush=True)
    return ub,candidates,ids,res,squares


adaptive_rlt.last=None
