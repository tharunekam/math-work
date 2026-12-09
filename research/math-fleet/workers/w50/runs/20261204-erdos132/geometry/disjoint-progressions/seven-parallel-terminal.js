/* Isolated parallel seven-color geometries. Each retained shape is presented as
 an irreducible rational polynomial of degree at most three, with its Gram
 tuple affine in the primitive element. Reflection of the horizontal axis
 identifies d with -d. */
'use strict';
const {census}=require('./seven-parallel-fibers.js'),{factor}=require('./seven-unequal-terminal.js'),{primitiveZ}=require('../six-higher-model-nine-projection.js');
const {grade:fiber}=require('./saturated-observers.js');
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);a/=g;b/=g;return b===1n?String(a):a+'/'+b;}
function shapes(raw){
 const out=new Map();
 function rational(x,y,z){
  if(z<0n){x=-x;y=-y;z=-z;}if(x<0n)x=-x;
  const old=[z,4n*z,...[-2n,-1n,0n,1n,2n].map(k=>y+k*k*z+2n*k*x)];
  if(y*z<=x*x||old.some(v=>v<=0n)||new Set(old.map(String)).size!==7)return;
  const d=[rat(x,z),'0'],h=[rat(y,z),'0'],k=d[0]+'|'+h[0];
  out.set(k,{id:k,colors:7,p:[0,1],q:[['1','0'],['1','0'],d,d,h]});
 }
 for(const r of raw.points)rational(...r.xy.map(BigInt));
 for(const line of raw.lines){let [a,x,y]=line.l.map(BigInt);for(const r of line.rows)if(r.p.length>1)for(let f of factor(r.p.map(BigInt))){
  if(f.length===2){const b=f[1],s=-f[0];if(y)rational(s*y,-(a*b+x*s),b*y);else rational(-a*b,s*x,b*x);continue;}
  if(f.length===3&&f[1]*f[1]<4n*f[2]*f[0])continue;
  let D,H;if(y){
   const flipped=primitiveZ(f.map((v,j)=>j%2?-v:v)),kk=f.join(),k2=flipped.join();
   const sg=kk>k2||kk===k2&&x*y>0n?-1n:1n;if(sg<0n)f=flipped;
   D=['0','1'];H=[rat(-a,y),rat(-sg*x,y)];
  }else{D=[rat(a*x>0n?a:-a,x),'0'];H=['0','1'];}
  const k=f.join()+'|'+D.join()+'|'+H.join();out.set(k,{id:k,colors:7,p:f.map(Number),q:[['1','0'],['1','0'],D,D,H]});
 }}
 return [...out.values()];
}
function grade(s){const F=require('./six-number-field.js').field(s.p),d=F.affine(s.q[2]),H=F.affine(s.q[4]);if(F.is0(F.sub(H,F.sq(d))))return {id:s.id,collinear:true};try{return fiber(s);}catch(e){if(String(e).includes('physical exact palette count'))return {id:s.id,collision:true};throw e;}}
module.exports={shapes,grade};if(require.main===module){const z=shapes(census());for(const s of z)console.log(JSON.stringify(grade(s)));}
