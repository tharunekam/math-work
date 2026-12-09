'use strict';
const fs=require('fs'),path=require('path');
const {pp,old,pins,q,vsub,generator,descriptors,specialization}=require('./moving-124-polynomials.js');
const {Z,I,add,sub,mul,scale,gcd,quotient,primitive,squarefree}=pp;
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
function normalized(x,y,d){
 const g=gcd(gcd(x,y),d);x=quotient(x,g);y=quotient(y,g);d=quotient(d,g);
 function ng(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
 const c=[...x,...y,...d].reduce(ng,0n)*(d.at(-1)<0n?-1n:1n);
 return [x.map(z=>z/c),y.map(z=>z/c),d.map(z=>z/c)];
}
function genericBoard(results){
 const ids=descriptors(),vals=new Map();
 const k=p=>p.map(a=>a.join(',')).join('/');
 function spin(P){const [x,y,d]=P;return normalized(sub(mul([1n,1n],d),add(x,y)),add(mul([0n,1n],d),x),d);}
 const core=pins.map(p=>normalized(...p,I));const pinsOnly=new Set(core.map(k));
 for(let i=0;i<ids.length;i++)for(const r of results[i].generic){
  if(r==='both')throw Error('generic quadratic branch');
  const w=r.length?r.split(',').map(BigInt):Z,G=generator(ids[i]);let P=normalized(add(G.coord[0],mul(G.direction[0],w)),add(G.coord[1],mul(G.direction[1],w)),G.den);
  for(let j=0;j<3;j++){if(!pinsOnly.has(k(P)))vals.set(k(P),P);P=spin(P);}
 }
 return {core,extra:[...vals.values()]};
}function smallFactors(p){
 p=primitive(p);if(p.length<3)return [p];
 function divisors(x){x=x<0n?-x:x;let r=[];for(let i=1n;i*i<=x;i++)if(x%i===0n){r.push(i);if(i*i!==x)r.push(x/i);}return r;}
 if(!p[0])return [[0n,1n],...smallFactors(p.slice(1))];
 const a0=divisors(p[0]),lead=divisors(p.at(-1));
 function tryFactor(q){const g=gcd(p,q);if(g.length>1&&g.length<p.length)return [...smallFactors(g),...smallFactors(quotient(p,g))];return null;}
 for(const a of lead)for(const b of a0)for(const sign of [1n,-1n]){let r=tryFactor([b*sign,a]);if(r)return r;}
 if(p.length===5){
   const [c0,c1,c2,c3,c4]=p;
   for(const a of lead)for(const k of a0)for(const sign of [1n,-1n]){
     const c=k*sign,d=c4/a,f=c0/c,det=a*f-c*d;
     let middle=[];
     if(det!==0n){
       const N=a*c1-c*c3;if(N%det)continue;middle=[N/det];
     }else{
       const e0=c2-a*f-c*d,Q=(c3*c3-4n*d*a*e0);if(Q<0n)continue;
       let u=0n;
       if(Q){u=1n<<BigInt((Q.toString(2).length+1)>>1);for(;;){let v=(u+Q/u)/2n;if(v>=u)break;u=v;}}
       if(u*u!==Q)continue;
       for(const x of [c3+u,c3-u])if(x%(2n*d)===0n)middle.push(x/(2n*d));
     }
     for(const b of middle){let r=tryFactor([c,b,a]);if(r)return r;}
   }
 }
 if(p.length>5)throw Error('higher degree factor');
 return [p];
}
function combineRecord(q){
 const lc=q.at(-1);function frac(a,b){let x=a<0n?-a:a,y=b<0n?-b:b;while(y){[x,y]=[y,x%y];}
    if(b<0n)x=-x;a/=x;b/=x;return b===1n?String(a):String(a)+'/'+String(b);}
 function rem(p){p=p.slice();let d=1n;
   while(p.length>=q.length){const shift=p.length-q.length,u=p.at(-1);p=scale(p,lc);d*=lc;
      for(let j=0;j<q.length;j++)p[j+shift]-=u*q[j];pp.trim(p);}
   return Array.from({length:q.length-1},(_,i)=>frac(p[i]||0n,d));
 }
 return {f:q.map(x=>frac(x,lc)),lengths:old.map(rem)};
}
function exclusions(q){return old.some((a,i)=>gcd(a,q).length===q.length||old.slice(0,i).some(b=>gcd(sub(a,b),q).length===q.length));}
function carriers(results){
 const by=new Map();for(const row of results)for(let s of row.factors)for(const q of smallFactors(s.split(',').map(BigInt)))if(!exclusions(q))by.set(q.join(','),q);
 return [...by.values()].sort((a,b)=>a.length-b.length||a.join(',').localeCompare(b.join(',')));
}function genericGrades(results){
 const {core,extra}=genericBoard(results),all=[...core,...extra];
 if(all.some(p=>p[2].length!==1||3n%p[2][0]!==0n))throw Error('nonconstant generic denominators');
 const points=all.map(([x,y,d])=>[scale(x,3n/d[0]),scale(y,3n/d[0])]);
 const labels=[],ids=new Map(),matrix=[];
 for(let j=0;j<points.length;j++){matrix[j]=[];for(let i=0;i<j;i++){const p=q(vsub(points[j],points[i])),key=p.join(',');
   if(!ids.has(key)){ids.set(key,labels.length);labels.push(p);}matrix[j].push(ids.get(key));
 }}
 const carriers=new Map();for(let j=0;j<labels.length;j++)for(let i=0;i<j;i++){
   const t=squarefree(sub(labels[i],labels[j]));if(t.length<2)continue;
   for(const a of smallFactors(t))if(!exclusions(a))carriers.set(a.join(','),a);
 }
 function gradeAt(mod){
   function key(p){if(!mod)return p.join(',');
     let d=1n;p=p.slice();while(p.length>=mod.length){
       const k=p.length-mod.length,h=p.at(-1);d*=mod.at(-1);p=scale(p,mod.at(-1));
       for(let j=0;j<mod.length;j++)p[j+k]-=h*mod[j];pp.trim(p);
     }
     function gc(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
     const g=p.reduce(gc,d);
     return p.map(a=>a/g).join(',')+'/'+d/g;
   }
   const h=new Map(),map=labels.map(p=>{const k=key(p);if(!h.has(k))h.set(k,h.size);return h.get(k);});
   const table=matrix.map(row=>row.map(i=>map[i])),m=new Int16Array(h.size),sel=Array.from({length:9},(_,i)=>i);
   for(const j of sel)for(const v of table[j])m[v]++;
   let maximum=0,minRare=100,boards19=0;
   function visit(start,k){const n=sel.length;maximum=Math.max(maximum,n);
     if(n===19){let rare=0;for(const v of m)if(v&&v<=19)rare++;minRare=Math.min(minRare,rare);boards19++;}
     for(let j=start;j<table.length;j++){
       let add=0;for(const i of sel)if(m[table[j][i]]++===0)add++;
       if(k+add<=9){sel.push(j);visit(j+1,k+add);sel.pop();}
       for(const i of sel)m[table[j][i]]--;
     }
   }
   const k=m.reduce((a,b)=>a+Number(!!b),0);if(k!==5)throw Error('core palette collapsed');visit(9,k);
   return {maximum,boards19,minRare:boards19?minRare:null};
 }
 const records=[];for(const [p,q] of carriers)records.push({q:p,...gradeAt(q)});
 return {points:points.map(p=>p.map(q=>q.join(','))),distinctPairPolynomials:labels.length,generic:gradeAt(null),records};
}
function replay(pattern){
 const perm=[1,3,8,5,6,4,0,7,2];let k=0;
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(sub(q(vsub(pins[perm[i]],pins[perm[j]])),old[pattern[k++]]).length)throw Error('incorrect chart');
 const ds=descriptors(),projection=[],cache=new Map();
 for(let i=0;i<ds.length;i++){
   projection.push(specialization(ds[i],cache));if(i%150===149)cache.clear();
 }
 const generic=genericGrades(projection),specialized=[];
 for(const q of carriers(projection)){
   const rec=combineRecord(q),c=candidates(pattern,rec),injectivity=verifyFibers(pattern,rec,c),hist=grade(c,26);
   specialized.push({q:q.join(','),prime:c.p,root:c.z,basis:c.basis,candidates:c.nonpins.length,maxOrder:Math.max(...Object.keys(hist).map(Number)),
     injectivity,large:Object.fromEntries(Object.entries(hist).filter(([n])=>+n>=19))});
 }
 if(ds.length!==870||generic.points.length!==28||generic.records.length!==264||specialized.length!==122)throw Error('shape count');
 if(generic.generic.maximum>=19||generic.records.some(r=>r.maximum>=19))throw Error('generic cutoff');
 if(specialized.some(r=>r.maxOrder>21||Object.values(r.large).some(a=>a.minRare<5)))throw Error('specialized frequency cutoff');
 return {projection,generic,specialized};
}
if(require.main===module){
 const root=process.argv[2],pattern=JSON.parse(fs.readFileSync(path.join(root,'certificates/L9.json'))).patterns[124];
 const result=replay(pattern);
 for(const key of ['projection','generic','specialized']){
   const file=key==='specialized'?'moving-124-specialized.json':'moving-124-'+key+'.json';
   const saved=JSON.parse(fs.readFileSync(path.join(__dirname,file)));
   if(JSON.stringify(result[key])!==JSON.stringify(saved))throw Error('replay differs in '+key);
 }
 console.log('family 124: 870 generator orbits, 122 specialized field records, 264 generic collision records; PASS');
}
