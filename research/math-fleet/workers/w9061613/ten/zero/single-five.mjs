import {scanRows} from '../../nine/row-scan.mjs';
function ordinaryPhases(d,P,scanRows) {
 const scan=scanRows(d),steps=new Map,near=Array.from({length:6},()=>new Set),far=Array.from({length:6},()=>new Set),rows=[];
 function next(S,h){let W=new Set;for(const q of S){const key=q+h*2**(2*d+4);let V=steps.get(key);if(!V){V=[...scan(q,h)];steps.set(key,V)}for(const v of V)W.add(v);}return W;}
 let Z=new Set([0]);for(let i=0;i<=46;i++){
   if(i>=13)for(const q of Z)far[i%6].add(q);
   if(i>=15)for(const q of Z)near[i%6].add(q);
   rows.push(Z);
   let h=0;for(const [x,y]of P)if(x===i&&y<d)h|=1<<y;
   Z=next(Z,h);
 }
 const cycle=rows[40].size===rows[46].size&&[...rows[40]].every(x=>rows[46].has(x));
 if(!cycle)throw Error('ordinary prefix does not recur');
 return {near,far,counts:near.map(A=>A.size),farCounts:far.map(A=>A.size),steps:steps.size};
}
function spent(d,nearP,farP,scanRows){const A=ordinaryPhases(d,nearP,scanRows),B=ordinaryPhases(d,farP,scanRows),scan=scanRows(d),lo=2**d-1,base=2**(d+2),flags=[],counts=[];function partnerSet(S){const Q=new Set;for(const q of S){const a=Math.floor(q/base),b=q%base;for(let i=0;i<4;i++)for(let j=0;j<4;j++){const v=(lo&~b)|(i<<d),w=(lo&~a)|(j<<d);if(!(v&b)&&!(w&a))Q.add(v*base+w);}}return Q;}for(let r=0;r<6;r++){const f=(9-r)%6,good=partnerSet(B.far[f]),pp=[];for(let y=0;y<15;y++){let reach=0;for(const u of A.near[r])for(let v of scan(u,y<d?1<<y:0))if(good.has(v))reach++;if(reach){flags.push([r,y]);pp.push([y,reach]);}}counts.push([r,A.near[r].size,B.far[f].size,pp]);}return {d,flags,counts,near:A.counts,far:B.farCounts};}
const D=[[[0,0],[0,2]],[[0,0],[2,0]],[[0,3],[3,2]],[[2,3],[3,0]]];
const A=[];for(let i=0;i<4;i++)for(let j=0;j<4;j++)A.push([i,j,spent(5,D[i],D[j],scanRows).flags]);
console.log(JSON.stringify(A));
