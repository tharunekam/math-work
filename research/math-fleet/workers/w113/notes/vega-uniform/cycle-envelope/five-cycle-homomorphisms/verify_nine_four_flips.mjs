import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyFourFlips(rows,tree) {
  const need=(x,why)=>{if(!x)throw Error(why)};
  const range=n=>Array.from({length:n},(_,i)=>i), nonnegative=x=>x<0n?0n:x;
  const sum=q=>q.reduce((a,b)=>a+b,0n),abs=x=>x<0n?-x:x;
  // The exceptional parameter simplex is 2s+y+e<=1. Double the units so all its corners are integral.
  const vertices=[[0n,0n,0n],[1n,0n,0n],[0n,2n,0n],[0n,0n,2n]];
  const [normalization,W]=[2n,8n], signPatterns=new Map();let identities=0;
  function G(w,r){
    const [a,b,c,d]=w;
    return [nonnegative(r-a)+nonnegative(r-W+d)-nonnegative(r-normalization)-nonnegative(r-3n*normalization),
      nonnegative(r-a-b)-nonnegative(r-2n*normalization)];
  }
  for(const [s,y,e] of vertices){
    const a=2n+s+y,b=2n-y,c=2n-2n*s-y-e,d=2n+s+y+e;
    need(a+b+c+d===W && [a,b,c,d].every(v=>v>=0n),'adverse simplex corner');
    for(const j of [2,3,4]){
      const r=2n*BigInt(j);
      for(const [name,w] of [['A',[a,b,c,d]],['D',[d,c,b,a]]]){
        const args=[r-w[0],r-W+w[3],r-w[0]-w[1],r-normalization,r-3n*normalization,r-2n*normalization];
        args.forEach((v,i)=>{const key=name+j+'/'+i;if(!signPatterns.has(key))signPatterns.set(key,new Set());signPatterns.get(key).add(Math.sign(Number(v)));});
        const expected=name==='A'?(j===2?[-s-y,0n]:[e,-s]):(j===2?[-s-y-e,s]:[-e,s]);
        const [first,second]=G(w,r);need(first===expected[0]&&second===expected[1],'symbolic endpoint identity');
        identities+=2;
      }
    }
  }
  for(const signs of signPatterns.values())need(!(signs.has(1)&&signs.has(-1)),'nonaffine hinge on certified parameter simplex');

  const source=[0,2,4,5,6,7,8,9,10],V=range(9),N=[4,0,2,7],P=[3,8],Q=[5,6];
  const graph=V.flatMap(i=>V.filter(j=>i<j&&(rows[source[i]]>>source[j]&1)).map(j=>[i,j]));
  const energy=x=>graph.reduce((s,[i,j])=>s+x[i]*x[j],0n);
  const den=v=>v[0]+4n*v[1]+2n*v[2]+4n*v[3],gcd=(a,b)=>b?gcd(b,a%b):a;
  function midpoint(a,b){const y=a.map((v,i)=>v*den(b)+b[i]*den(a)),g=y.reduce(gcd,0n);return y.map(v=>v/g)}
  const cuts=new Map(tree.map(t=>[t.path,t])),once=new Set(),profiles=[
    [4n,4n,4n,4n],[11n,1n,0n,4n],[2n,4n,7n,3n],[0n,0n,0n,16n],
    [6n,3n,0n,7n],[3n,7n,6n,0n],[0n,6n,7n,3n],[7n,0n,3n,6n]
  ];
  let trials=0,saved=0;
  function walk(vs,path){
    const row=cuts.get(path);need(row&&!once.has(path),'real source prefix');once.add(path);
    if(row.bisect){
      const [i,j]=row.bisect,m=midpoint(vs[i],vs[j]);
      for(const [k,c] of [[i,'0'],[j,'1']]){const v=vs.slice();v[k]=m;walk(v,path+c)}
      return;
    }
    const L=vs.reduce((a,v)=>a*den(v),1n), alpha=[5n,1n,3n,2n], beta=alpha.map((v,i)=>v*(L/den(vs[i]))),M=2n*L*sum(alpha);
    const x=V.map((j)=>sum(vs.map((_,i)=>beta[i]*BigInt(row.x[i][j]))));
    const cap=V.map(j=>2n*sum(vs.map(([h,a,u,q],i)=>beta[i]*(j===1?h:N.includes(j)?a:P.includes(j)?u+q:q))));
    for(const profile of profiles){
      const old=x.map(t=>4n*t),w=cap.map(t=>4n*t);
      N.forEach((j,k)=>w[j]=cap[j]*profile[k]);
      const selectedN=sum(N.map(i=>old[i])),costWithout=energy(old);
      let best;
      for(const flip of [0,1,2,3]){
        const z=old.slice();
        if(flip&2)[z[P[0]],z[P[1]]]=[z[P[1]],z[P[0]]];
        if(flip&1)[z[Q[0]],z[Q[1]]]=[z[Q[1]],z[Q[0]]];
        const price=range(4).map(k=>z[P[k>>1]]+z[Q[k&1]]);
        const order=range(4).sort((j,k)=>price[j]<price[k]?-1:price[j]>price[k]?1:j-k);
        let residual=selectedN;
        for(const i of order){const j=N[i];z[j]=residual<w[j]?residual:w[j];residual-=z[j]}
        need(residual===0n&&sum(z)*2n===4n*M&&sum(w)===4n*M&&z.every((t,i)=>0n<=t&&t<=w[i]),'arbitrary N physical selector');
        const c=energy(z);if(best===undefined||c<best)best=c;
      }
      need(best<=costWithout&&50n*best<(4n*M)**2n,'four-flip physical comparison');
      if(best<costWithout)saved++;trials++;
    }
  }
  const h=[1n,0n,0n,0n],a=[0n,1n,0n,0n],u=[0n,0n,1n,0n],q=[0n,0n,0n,1n],c=[2n,1n,2n,0n];
  walk([c,h,a,q],'0');walk([c,a,u,q],'1');walk([c,u,h,q],'2');
  need(once.size===tree.length,'missed original tetrahedron');
  return {exactExceptionalEndpointIdentities:identities,certifiedHingeSignRegions:signPatterns.size,
    symbolicDomain:'s,y,e >= 0 and 2s+y+e <= 1',originalTetrahedralCells:(tree.length+3)/2,
    physicalRearrangements:trials,strictImprovements:saved,allowedOperations:'Independent flips of P and Q, zero pair interchanges'};
}
const get=n=>readFileSync(new URL(n,import.meta.url),'utf8'),sha=t=>createHash('sha256').update(t).digest('hex');
const guard=get('../../../c00-sharpness/C00PrimitiveGuard.lean'),tree=get('nine-pair-mean-tree.json');
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(tree)!=='45bbd4696e84c6236905a3491a9264875d5fdaf91d46b026ccc8759225c8021d')throw Error('source SHA');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('row index');return +m[2]});
console.log(JSON.stringify({originalGraphSHA256:sha(guard),treeSHA256:sha(tree),...verifyFourFlips(rows,JSON.parse(tree))},null,2));