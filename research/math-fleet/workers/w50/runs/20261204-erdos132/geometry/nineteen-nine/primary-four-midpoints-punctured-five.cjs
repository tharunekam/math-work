'use strict';
const {polynomial:{add,sub,sc,mul,sq,gcd,quotient,exclude,A,U,z,one,two,four}}=require('./primary-four-midpoints-seven-chords.cjs');
const key=p=>p.join(',');
function radical(p){return p.length>1?quotient(p,gcd(p,p.slice(1).map((v,i)=>v*BigInt(i+1)))):p;}
function chartSeeds(chart){
 const palette=[four,...A.slice(1,5).map(v=>add(two,v)),...A.slice(1,5).map(v=>sub(two,v))];
 const {core,single,field}=chart, e=core[1], den=U[e-1], prev=k=>k===1?[]:U[k-2];
 return {palette,core,single,field,denominator:one,walls:[sub(sq(z),four),den],
  seed(s,h0,h1){const x=mul(den,h0),y=add(h1,mul(prev(e),h0));
  const norm=sub(sub(add(sq(x),sq(y)),mul(z,mul(x,y))),mul(sq(den),mul(sub(four,sq(z)),sub(sc(s,2),four))));
  const at=v=>v===-1?sub(mul(z,x),y):v===0?x:sub(mul(U[v-1],y),mul(prev(v),x));
  const projections=[sc(at(e),-1),...core.slice(2).flatMap(v=>[at(v),sc(at(v),-1)]),...(single===null?[]:[at(single)])];
  return {norm,den,projections};}};
}
function hexagonSeeds(withSingleton=true){
 // Let t = tan(phi/2)/sqrt(3), B=1+3t², X=2B cos(phi), Y=2B cos(phi-pi/3).
 const B=[1n,0n,3n], X=[2n,0n,-6n], Y=[1n,6n,-3n];
 const palette=[sc(B,4),B,sc(B,3),...[X,Y,sub(Y,X)].flatMap(v=>[add(sc(B,2),v),sub(sc(B,2),v)])];
 return {palette,core:['1','omega','omega^2','q'],single:withSingleton?'q omega':null,field:[],denominator:B,walls:[B],
  seed(s,h0,h1){
   const norm=sub(sub(add(sq(h0),sq(h1)),mul(h0,h1)),mul(B,sub(sc(s,6),sc(B,12))));
   const den=sc(B,3), h2=mul(den,sub(h1,h0));
   const hq=add(mul(sub(sc(X,2),Y),h0),mul(sub(sc(Y,2),X),h1));
   const hqw=add(mul(sub(X,sc(Y,2)),h0),mul(add(X,Y),h1));
   return {norm,den,projections:[sc(mul(den,h1),-1),h2,sc(h2,-1),hq,sc(hq,-1),...(withSingleton?[hqw]:[])]};
  }};
}
function grades(chart){
 const model=chart.hexagon?hexagonSeeds(chart.single!==null):chartSeeds(chart), {palette,core,single,field,denominator}=model;
 const walls=[...model.walls,...palette,...palette.flatMap((a,i)=>palette.slice(i+1).map(b=>sub(a,b)))];
 const generic=[],records=[];
 function valid(p,extra){if(!p.length)return [];let g=radical(p);for(const b of walls.concat([extra])){g=exclude(g,b);if(g.length<2)return one;}return g;}
 for(let j=0;j<9;j++)for(let k=0;k<9;k++)for(let h=0;h<9;h++){
  const s=add(palette[j],palette[k]),off=sub(s,sc(denominator,4));
  if(!off.length)continue; // all nine pins are already on the circle
  const h0=sub(s,sc(palette[j],2)),h1=sub(s,sc(palette[h],2));
  const {norm,den,projections}=model.seed(s,h0,h1);
  let g=valid(gcd(field,norm),off);
  if(g.length===1)continue;
  for(const H of projections){
   const eq=palette.map(v=>sub(mul(den,sub(s,sc(v,2))),H));
   if(eq.some(b=>!b.length))continue;
   let p=one;for(const b of eq)p=mul(p,b);
   g=valid(gcd(g,p),off);
   if(g.length===1)break;
  }
  if(!g.length)generic.push([j,k,h]);else if(g.length>1)records.push({seed:[j,k,h],f:g});
 }
 // Split square-free factors until each point of a stratum has one common list of possible seeds.
 const cells=[];
 for(const {seed,f} of records){let rem=f;const before=cells.length;for(let i=0;i<before;i++){const c=cells[i],d=gcd(c.f,rem);if(d.length<2)continue;
   if(d.length===c.f.length)c.seeds.push(seed);
   else{cells.push({f:d,seeds:[...c.seeds,seed]});c.f=quotient(c.f,d);}
   rem=quotient(rem,d);if(rem.length<2)break;}
  if(rem.length>1)cells.push({f:rem,seeds:[seed]});
 }
 return {chart:chart.name,core,single,generic,maximum:generic.length+Math.max(0,...cells.map(c=>c.seeds.length)),fields:cells.map(c=>({f:key(c.f),seeds:c.seeds}))};
}
function charts(){const out=[{name:'consecutive',core:[0,1,2,3],single:-1,field:[]}];
 for(const n of [9,10]){const seen=new Set();for(let mask=0;mask<16;mask++){
  const E=[1,2,3,4].map((v,j)=>mask&(1<<j)?n-v:v),all=[0,...E];
  if(n%2===0&&all.some((v,i)=>all.slice(i+1).some(w=>Math.abs(v-w)===n/2)))continue;
  const key=[E.slice().sort((a,b)=>a-b),E.map(x=>n-x).sort((a,b)=>a-b)].map(r=>r.join(',')).sort()[0];if(seen.has(key))continue;seen.add(key);
  const a=Math.min(...E),core=E.map(v=>v-a).sort((a,b)=>a-b);
  out.push({name:'regular-'+(2*n)+'-'+key,core,single:n-a,field:n===9?[-1n,-3n,0n,1n]:[5n,0n,-5n,0n,1n]});
 }}return out;}
function run(){return [...charts(),{name:'six-plus-three-hexagon-cosets',hexagon:true}].map(grades);}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
module.exports={grades,charts,run};
