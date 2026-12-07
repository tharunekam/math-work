import {nilRing} from './nilpotent-gaussians.mjs';
export function auditNil(){
 const R=nilRing();let rows=[];
 for(const [B,C]of [[1,2],[1,3],[2,3]])for(let b=0;b<7;b++)for(let c=0;c<7;c++){
  const co=[0,B,C],j=[0,b,c],V=co.map((h,i)=>R.mono(h,j[i])),S=[R.Z(),...V];
  const choices=co.map((h,i)=>{const out=[];for(let e=0;e<4;e++)if(e!==h)for(let t=0;t<7;t++){
    const Y=R.inc(V[i],R.mono(e,t),-1);if(R.allowed([...S,Y]))out.push({e,t,Y});}return out;});
  let accepts=0,example;
  for(let y of choices[0])for(let z of choices[1]){if(!R.allowed([...S,y.Y,z.Y]))continue;for(let w of choices[2]){
    if(!b&&!c&&!y.t&&!z.t&&!w.t)continue;
    if(R.allowed([...S,y.Y,z.Y,w.Y])){accepts++;example||=[y.e,y.t,z.e,z.t,w.e,w.t];}}}
  rows.push({B,C,b,c,single:choices.map(k=>k.length),accepts,example});
 }return rows;
}