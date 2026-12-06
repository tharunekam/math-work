function check(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let pairs=0, common=0, distinct=0, overlap1=0, overlap3=0, overlap0=0, rowChecks=0, certificates=0;
 const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
 const bits=x=>Array.from({length:10},(_,i)=>1<<i).filter(b=>x&b);
 const masks=(n,k)=>Array.from({length:1<<n},(_,i)=>i).filter(i=>pc(i)===k);
 const F=63, rr=[];for(let I of masks(6,3))for(let E of masks(4,2))rr.push({I,E:E<<6});
 const co=r=>bits(r.I).map(i=>(F^(r.I^i))|r.E);
 const one=c=>bits(c&~F).map(x=>c^x);
 const req=r=>new Set(co(r).flatMap(one));
 const incidence=(r,c)=>{if((r&c)!==r||pc(c^r)!==1)return 0;return pc(c&((c^r)-1))%2?-1:1};
 for(let i=0;i<rr.length;i++)for(let j=i+1;j<rr.length;j++){
  pairs++;let r=rr[i],s=rr[j],C=co(r),D=co(s),shared=C.filter(c=>D.includes(c));
  assert(shared.length<=1,"coface uniqueness");
  if(shared.length){common++;let base=new Set([...C,...D].filter(c=>c!==shared[0]).flatMap(one));assert(base.size===8,"common base");for(let z of one(shared[0])){let q=new Set([...base,z]);assert(q.size===9,"common required");let ep=new Set([...q].flatMap(a=>bits(F^ (a&F)).map(b=>F^b|(a&~F))));assert(ep.size<=8,"common endpoint capacity")}continue}
  distinct++;let Q=new Set([...req(r),...req(s)]),o=12-Q.size;
  assert([0,1,3].includes(o),"overlap");
  if(o===0){overlap0++;continue}
  if(o===3){overlap3++;assert(r.I===s.I&&pc(r.E&s.E)===1,"triple packing");continue}
  overlap1++;assert(pc(r.I&s.I)===2&&pc(r.E&s.E)===1,"overlap one");
  let U=r.I|s.I,x=r.E&s.E,T=F|x;
  let endpoints=new Set([...Q].flatMap(a=>bits(F^(a&F)).map(b=>(F^b)|(a&~F))));
  assert(Q.size===11&&endpoints.size===10&&pc(U)===4,"forced endpoint chart");
  let rows=[...bits(U).map(b=>F^b),...Q,(F^r.I)|r.E,(F^s.I)|s.E];
  let cols=[F,...endpoints,...C,...D];
  assert(new Set(rows).size===17&&new Set(cols).size===17,"chart size");
  let v=cols.map(c=>incidence(c,T));assert(v.filter(Boolean).length===5&&v[0]!==0,"kernel support");
  for(let a of rows){let z=cols.reduce((sum,c,k)=>sum+incidence(a,c)*v[k],0);assert(z===0,"signed kernel");rowChecks++}certificates++;
 }
 let profiles=[];for(let c=11;c<=13;c++)for(let e=16;e<=2*c;e++)for(let l=0;l<=13-c;l++)for(let t=0;t<=13-c-l;t++)for(let A=0;A<=8;A++){let h=13-c-l-t,B=8-A;if(h!==0||e+2*A>2*c+2*l||B>3*t)continue;profiles.push({c,e,l,t,A,B})}
 assert(profiles.every(p=>p.c===11&&p.l===0&&p.t===2&&[5,6].includes(p.B)),"scalar profiles");
 return {pairs,common,distinct,overlap0,overlap1,overlap3,certificates,rowChecks,profiles,status:"passed"};
}
console.log(JSON.stringify(check()));
