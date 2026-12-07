# A small core generating short direction relations

Written finite theorem and executed arithmetic audit. Not a Lean or stock verdict; does not solve the modular child or the prize root.

## Theorem

Let D be a nonempty set of m distinct directions in [1,n]. Choose k distinct sites x_d+i*d, 0<=i<k, for each d in D in Z or Z/qZ, and let their union have s sites. Suppose 3<=a<=k, t>=1 and

    a*(a-1)^(t-1)>m.

There is a subset B of D such that

    (k-a+1)*|B| <= s,

and for each d in D minus B there is a relation with support J_d contained in B union {d}, containing d, and with

    2<=|J_d|<=2t,     1<=|h_e|<=k-1 for e in J_d,
    sum_{e in J_d} h_e*e = 0 (in the ambient group).

All m-|B| coefficient vectors are linearly independent over Q. For cyclic groups the relations are also integer equalities whenever q>2t*(k-1)*n. This gives a simultaneous bounded-support certificate, with one pivot per noncore direction and no relations between distinct noncore directions needed in the certificate.

### Proof

Consider the bipartite incidence graph whose left vertices are rows and whose right vertices are the s sites. Every row has exactly k neighbors. Greedily take a maximal subset B of rows such that the induced row-site incidence graph has no simple cycle of length at most 4t. Such a set exists by finite greedy insertion. Any excluded row d, when added to B, creates such a cycle; the cycle must contain d, since the graph on B alone has no such cycle. The cycle uses distinct row vertices, and at each row e the incoming and outgoing sites differ by (j'-j)*e for distinct indices j,j' in [0,k-1]. Summing around the cycle cancels the starts. This is the required relation, with at most 2t rows and nonzero coefficients bounded by k-1. For each d outside B its coefficient is nonzero in its own vector and zero in the vector for every other noncore direction. Thus the vectors are independent over Q. The absolute value of the integer sum is at most 2t*(k-1)*n, giving the claimed lift under the strict modulus bound.

To bound |B|=r, repeatedly delete any row vertex of current degree <a and any site vertex of current degree <2. If every vertex is deleted, counting edges when their first endpoint is deleted gives k*r <= (a-1)*r+s, hence (k-a+1)*r<=s. If some vertices survive, every surviving row has degree >=a and every surviving site has degree >=2. Starting at one row, there are at least a*(a-1)^(t-1) nonbacktracking walks of length 2t (each intervening site allows at least one forward step). With no simple cycle of length <=4t, these walks are simple paths with distinct endpoints: a repeat in a path gives a shorter cycle, and two different simple paths with the same endpoints have a cycle in their union. Their endpoints are rows, so there can be at most r<=m such walks, contradicting the hypothesis. Therefore the deletion process removes everything, giving the bound.

Greedy implementation: on adding a row, find a simple path of length <=4t-2 between two distinct sites of that row in the graph of previously accepted rows, using breadth-first search. Such a path exists exactly when insertion creates a simple cycle of length <=4t. If it exists, reject the row and store the cycle relation; otherwise add the row. All previously accepted rows stay in B, so the stored relations already satisfy the final support property.

## Consequence for a possible deficient family

For k=ceil(n^alpha), alpha>0 fixed, take a=max(3,ceil(sqrt(k))) and t=ceil(2/alpha)+3 for sufficiently large n. Then a*(a-1)^(t-1)>n>=m, and k-a+1=(1-o(1))*k. If |D|>b*s, then

    |B| < (1+o(1))*m/(b*k).

In particular for b=ceil(n^beta), alpha,beta>0 and alpha+beta<1/j, use q=1+2t*(k-1)*n (or increase it to exceed n). For all sufficiently large n this q and these k,b satisfy the permissible modulus and integer-power budget (n*k*b+1)^j<=n^(j+1). All the short relations then hold over Z. A counterexample must have a core of relative size O(n^(-alpha-beta)) and m-|B| independent bounded-support relations, with each noncore direction given by a bounded-coefficient rational expression in at most 2t-1 core directions.

This strengthens ShortRelationPacking.md, which extracts a positive fraction of pairwise disjoint supports, in a different direction: the present supports may intersect on B, but the noncore pivots give nearly full row rank. The rank is that of the relation coefficient vectors in Q^D, not the rank of the numerical integers d as elements of Q. The core is specific to the chosen configuration; no upper bound on the number of such cores across all starts is claimed. Dense intervals of directions can have many short relations. Therefore the theorem does not rule out general counterexamples or improve the known uniform matching exponent. No historical novelty claim.

## Executed deterministic replay

The exact function below was executed in the JavaScript runtime before this commit. It constructs the incidence graph, extracts actual cycles, checks nonzero coefficients, support, unique pivots and the core bound. It covers integer starts, prime modulus 37, a large modulus satisfying the lifting bound, and a dedicated three-row triangle. The replay is a finite sanity check, not the proof.

```js
function audit(){
 let configs=0,relations=0,coefficients=0,lifted=0,long=0,integer=0,modular=0,tri=0,maxSupport=0,coreChecks=0;
 function run(D,k,starts,q,a,t){
  const mod=x=>q?((x%q)+q)%q:x;
  const rows=new Map(D.map((d,i)=>[d,Array.from({length:k},(_,j)=>mod(starts[i]+j*d))]));
  const s=new Set([...rows.values()].flat()).size;
  const adj=new Map(), core=new Set(), cert=[];
  function link(u,v){if(!adj.has(u))adj.set(u,[]);if(!adj.has(v))adj.set(v,[]);adj.get(u).push(v);adj.get(v).push(u)}
  const site=x=>"s:"+x,row=d=>"r:"+d,val=x=>Number(x.slice(2));
  function path(src,dst){
   let prev=new Map([[src,null]]),depth=new Map([[src,0]]),Q=[src];
   for(let i=0;i<Q.length;i++){
    let u=Q[i];if(u===dst){let p=[];for(let v=u;v!==null;v=prev.get(v))p.push(v);return p.reverse()}
    if(depth.get(u)>=4*t-2)continue;
    for(const v of adj.get(u)||[])if(!prev.has(v)){prev.set(v,u);depth.set(v,depth.get(u)+1);Q.push(v)}
   }
   return null
  }
  for(const d of D){
   let R=rows.get(d);if(new Set(R).size!==k)throw Error("non-distinct sites");
   let P=null;
   for(let i=0;i<k&&!P;i++)for(let j=i+1;j<k&&!P;j++)P=path(site(R[i]),site(R[j]));
   if(!P){core.add(d);for(const x of R)link(row(d),site(x));continue}
   let C=[...P,row(d),P[0]],h=new Map();
   for(let i=1;i<C.length;i+=2){
    let e=val(C[i]),V=rows.get(e),h0=V.indexOf(val(C[i+1]))-V.indexOf(val(C[i-1]));
    if(!h0||Math.abs(h0)>=k||h.has(e))throw Error("coefficient");
    h.set(e,h0);
   }
   if(h.size<2||h.size>2*t||!h.has(d)||[...h.keys()].some(e=>e!==d&&!core.has(e)))throw Error("support");
   let z=[...h].reduce((v,[e,c])=>v+e*c,0);
   if(q?z%q!==0:z!==0)throw Error("relation");
   if(q&&q>2*t*(k-1)*Math.max(...D)){if(z!==0)throw Error("lift");lifted++}
   if(!q)integer++;else modular++;
   if(h.size>2)long++;if(h.size===3)tri++;
   maxSupport=Math.max(maxSupport,h.size);relations++;coefficients+=h.size;cert.push([d,h]);
  }
  if(a*(a-1)**(t-1)<=D.length)throw Error("walk bound");
  if((k-a+1)*core.size>s)throw Error("core bound");
  if(cert.length!==D.length-core.size)throw Error("rank");
  for(const [d,h] of cert)if([...h.keys()].some(e=>e!==d&&!core.has(e))||core.has(d))throw Error("pivot");
  configs++;coreChecks++;
  return cert.map(([d,h])=>[d,[...h]]);
 }
 let triangle=run([2,3,5],4,[0,2,0],0,3,2);
 if(!triangle.some(([d,h])=>h.length===3))throw Error("triangle control");
 for(const n of [5,9,15,21,25])for(const k of [4,6,9,12]){
  let a=Math.max(3,Math.ceil(Math.sqrt(k))),t=1;while(a*(a-1)**(t-1)<=n)t++;
  for(let subset=0;subset<3;subset++){
   const D=Array.from({length:n},(_,i)=>i+1).filter(d=>subset===0||subset===1&&d%2===1||subset===2&&d>n/2);
   for(const q of [0,37,4*t*(k-1)*n+1])for(let mode=0;mode<6;mode++){
    const starts=D.map((d,i)=>[0,-d*d,3*d%7,d*d%13,(i*19+d*7)%31,q-1-(d%5)][mode]);
    run(D,k,starts,q,a,t);
   }
  }
 }
 return {configs,relations,coefficients,lifted,long,integer,modular,tri,maxSupport,coreChecks,triangle,failures:0};
}
console.log(JSON.stringify(audit()));
```

Observed result:

```json
{
  "configs": 1081,
  "relations": 6203,
  "coefficients": 15489,
  "lifted": 1761,
  "long": 2263,
  "integer": 1762,
  "modular": 4441,
  "tri": 1708,
  "maxSupport": 7,
  "coreChecks": 1081,
  "triangle": [
    [
      5,
      [
        [
          2,
          1
        ],
        [
          3,
          1
        ],
        [
          5,
          -1
        ]
      ]
    ]
  ],
  "failures": 0
}
```

## Verification snapshot

Canonical main observed at 8a86813c1c0dfab375b6763e7bc251de77394d58. Exact reduction, H1 and MO489584 paths absent (404). The live candidate bytes were fetched in base64 and equal their respective bytes at cdb6f41f57c4b776a665aaf9fe1552b2988fc8e1: reduction blob 0a637cc3ddc6cbcbec3bee2b0c1ee1640ffd1738, H1 blob 357703e196a185a4d45df1e4e04fdaa563b89f91. The previous SHA-256 audit is unchanged. All three hosted runs 47730461658, 47730461659, 47731977092 have queued jobs, zero artifacts and 404 log reads. No new positive verdict. MO489584 #193210 and W116 priority #206831 remain open and unmerged. The operations registry blob 4e9f5b11f218d9cc28d9c721ffb6bf811e5a5f95 has W116 reconciliation references only; the legacy control blob 887ebfc47230a7cc9e13553f37fab0c9b8b5ecaa has neither. No matching active Erdős711 registry lease was found; preserve the worker claim. Signed priority was not certified. No upstream submission or merge.
