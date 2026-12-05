// Exact independent integer replay.
function replay(){
 const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n};
 const assert=(x,m)=>{if(!x)throw Error(m)};
 function cube(n){
  const es=[],idx=new Map(),faces=[];
  for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)){idx.set(i+":"+x,es.length);es.push([i,x]);}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1))faces.push((1<<idx.get(i+":"+x))|(1<<idx.get(i+":"+(x|1<<j)))|(1<<idx.get(j+":"+x))|(1<<idx.get(j+":"+(x|1<<i))));
  const sf=h=>faces.every(f=>(f&h)!==f);
  const valid=[];for(let h=0;h<1<<es.length;h++)if(sf(h))valid.push(h);
  const bits=h=>es.map((_,i)=>i).filter(i=>h>>i&1);
  return {n,es,faces,sf,valid,bits,max:Math.max(...valid.map(pop))};
 }
 function run(c,pairs,weighted){
  let s={dimension:c.n,pairs:0,commonDeletionCases:0,selectedGraphs:0,exactUnionChecks:0,weightedChecks:0,robustBudgetChecks:0,selectionDependentCases:0,example:null};
  const weight=h=>c.bits(h).reduce((t,i)=>t+1+(i*7+3)%5,0);
  for(const [H,J] of pairs){
   const U=H|J,A=H&~J,B=J&~H,C=H&J,D=A|B,as=c.bits(A),bs=c.bits(B);
   s.pairs++;
   // Enumerate all common-edge deletions on Q2. For Q3 enumerate all
   // when the shared set has <=4 edges, otherwise empty/full and singletons.
   let zz=[];
   if(weighted||pop(C)<=4){for(let z=C;;z=(z-1)&C){zz.push(z);if(!z)break;}}
   else zz=[0,C,...c.bits(C).map(i=>1<<i)];
   for(const Z of zz){
    const U0=U&~Z,C0=C&~Z;
    let opt=-1,wopt=-1;
    for(let k=D;;k=(k-1)&D){
     const G=C0|k;
     if(c.sf(G)){opt=Math.max(opt,pop(G));if(weighted)wopt=Math.max(wopt,weight(G));}
     if(!k)break;
    }
    const ls=c.faces.filter(f=>(f&U0)===f).map(f=>{
     const v=[];for(const a of c.bits(f&A))for(const b of c.bits(f&B))v.push([a,b]);assert(v.length,"bad full face");return v;
    });
    let min=Infinity,max=-1,wmin=Infinity;
    const count=ls.reduce((p,l)=>p*l.length,1);
    for(let code=0;code<count;code++){
     let v=code;const chosen=ls.map(l=>{const t=l[v%l.length];v=Math.floor(v/l.length);return t;});
     const adj=new Map(bs.map(b=>[b,[]]));for(const [a,b] of chosen)adj.get(b).push(a);
     const match=new Map();function aug(b,seen){for(const a of adj.get(b)){if(seen.has(a))continue;seen.add(a);if(!match.has(a)||aug(match.get(a),seen)){match.set(a,b);return true;}}return false;}
     for(const b of bs)aug(b,new Set());
     const nu=match.size;
     min=Math.min(min,nu);max=Math.max(max,nu);
     assert(nu>=bs.length-(c.max-pop(H))-pop(Z)&&nu>=as.length-(c.max-pop(J))-pop(Z),"common edge robustness");
     s.robustBudgetChecks++;s.selectedGraphs++;
     if(weighted){
      let cost=Infinity;
      for(let t=D;;t=(t-1)&D){
       if(chosen.every(([a,b])=>(t>>a&1)||(t>>b&1)))cost=Math.min(cost,weight(t));
       if(!t)break;
      }
      wmin=Math.min(wmin,cost);
     }
    }
    assert(opt===pop(U0)-min,"exact min matching formula");
    if(weighted){assert(wopt===weight(U0)-wmin,"weighted min cover formula");s.weightedChecks++;}
    if(min<max){s.selectionDependentCases++;if(!s.example)s.example={H,J,Z,min,max,opt};}
    s.commonDeletionCases++;s.exactUnionChecks++;
   }
  }
  return s;
 }
 const c2=cube(2),c3=cube(3),p2=[],p3=[];
 for(const h of c2.valid)for(const j of c2.valid)p2.push([h,j]);
 const m3=c3.valid.filter(h=>pop(h)===9);
 for(const h of m3)for(const j of m3)p3.push([h,j]);
 for(let t=0;t<1024;t++)p3.push([c3.valid[(t*113+7)%c3.valid.length],c3.valid[(t*271+19)%c3.valid.length]]);
 for(let t=0;t<256;t++)p3.push([m3[t%8],c3.valid[(t*137+11)%c3.valid.length]]);
 return [run(c2,p2,true),run(c3,p3,false)];
}
console.log(JSON.stringify(replay(),null,2));
