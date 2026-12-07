'use strict';
function verify(src){
 const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;};
 if(src.split('n!==49').length!==2||src.split('const s=BigInt(p)').length!==2)throw Error('test hook');
 const calc=mod(src.replace('n!==49','n<2').replace('const s=BigInt(p)','globalThis.testMomentRowCoefficients=y;const s=BigInt(p)')).capMoment,U=1000000n,qq=10n**12n;
 let tests=0,moments=0,images=0;
 for(let n=3;n<=7;n++){const sam={f:Array.from({length:n},(_,i)=>i),scale:Array(n).fill(String(qq))},perms=[],v=[],set=new Set;
 function rec(){if(v.length===n-1){const f=[0,...v],L=f.reduce((s,j,i)=>s+(j-i)**2,0);if(L>0&&L<=24)perms.push([f,L]);return;}for(let i=1;i<n;i++)if(!set.has(i)){set.add(i);v.push(i);rec();v.pop();set.delete(i);}}rec();images+=perms.length;
 for(const [p,kind] of [[2,'absolute'],[3,'signed'],[3,'absolute'],[4,'absolute'],[5,'absolute'],[8,'absolute']]){const info={};
 for(const [f,L]of perms){if(!info[L]){const z=calc(sam,L,980,1020,p,kind);info[L]=[z.unitsMillionths,globalThis.testMomentRowCoefficients.slice()];moments++;}
 const [upper,h]=info[L],D=BigInt(n)*1000000n,n2=BigInt(n*n),deg=BigInt(p);for(let test=0;test<3;test++){const y=Array.from({length:n},(_,i)=>BigInt(test===0?1000:test===1?980+i%5*10:1020-i%5*10));let sum=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){const t=y[i]*y[j]*BigInt(f[Math.abs(i-j)]),w=D-t,raw=(kind==='signed'?w:w<0n?-w:w)**deg;sum+=U*raw+(h[i]+h[j])*(t-D)*D**(deg-1n);}
 if(sum>BigInt(upper)*D**deg*n2)throw Error('unsound finite corrected bound');tests++;}}}}
 return {orders:[3,7],images,moments,tests};}
module.exports={verify};