"use strict";
function run(){
 let sections=0,nonunique=0,disjoint=0,tail=0,anchorTests=0,strict=0;
 for(const p of [7,11,13])for(let variant=0;variant<3;variant++){
  const mod=x=>(x%p+p)%p,m=Math.floor(p/2),comp=x=>x<m?0:1;
  const ok=(x,y,z)=>comp(x)===comp(y)&&((x+2*y+3*z+variant)%7!==0||variant===0);
  const F=(x,y,z)=>mod((1+comp(x))*x*y*z+(2+comp(x))*x*z+y*z+comp(x));
  for(let h=1;h<p;h++)for(let k=1;k<p;k++){
   const ms=[],fa=Array.from({length:p*p},()=>[]);
   for(let z=0;z<p;z++){const cls=new Map();for(let a=0;a<p;a++)for(let b=0;b<p;b++){
    const ak=mod(a+h),bk=mod(b+k);if(!ok(a,b,z)||!ok(ak,b,z)||!ok(a,bk,z)||!ok(ak,bk,z))continue;
    const v=mod(F(ak,bk,z)-F(a,bk,z)-F(ak,b,z)+F(a,b,z));
    if(!cls.has(v))cls.set(v,{x:new Set(),y:new Set(),n:0});
    const c=cls.get(v);c.x.add(a);c.y.add(b);c.n++;fa[a*p+b].push([z,v]);}
    if(cls.size>1)nonunique++;const seenX=new Set(),seenY=new Set();
    for(const c of cls.values()){if(c.n>c.x.size*c.y.size)throw Error('projection area');
     for(const x of c.x){if(seenX.has(x))throw Error('two marks share a row');seenX.add(x);}
     for(const y of c.y){if(seenY.has(y))throw Error('two marks share a column');seenY.add(y);}disjoint++;}
    for(let t=1;t<=Math.floor(p*p/4);t++){let small=0;for(const c of cls.values())if(c.n<t)small+=c.n;
     if(small*small>t*p*p)throw Error('small output tail');tail++;if(small)strict++;}
    ms.push(cls);sections++;
   }
   for(const ss of fa){if(ss.length<2)continue;const pop=ss.filter(([z,v])=>ms[z].get(v).n>=2),lookup=new Map(pop);
    for(const [z,v] of pop)for(const [w,u] of pop)for(const [x,s] of pop){const y=mod(z+w-x);if(!lookup.has(y))continue;
     if(mod(v+u-s-lookup.get(y)))throw Error('original shared-anchor vertical quad');anchorTests++;}}
  }}
 if(!nonunique||!strict||!anchorTests)throw Error('degenerate projection test');
 return {heightDirectionSections:sections,sectionsWithMultipleGenuineOutputs:nonunique,disjointMarkProjectionPairs:disjoint,
  integerThresholdBounds:tail,positiveLowOutputMass:strict,genuineSharedAnchorEqualities:anchorTests};
}
if(typeof module!=="undefined")console.log(JSON.stringify(run(),null,2));
