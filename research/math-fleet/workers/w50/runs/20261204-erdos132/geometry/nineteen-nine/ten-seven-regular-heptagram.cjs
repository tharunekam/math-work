'use strict';
const {circleField}=require('../verify_eight_seven_chords.js');
function run(){const R=circleField(7),{one,root,plus,minus,times,shift,gcd,without,constPoly,pack}=R;
 const x=shift([one],1),y=times(x,x),tr=Array.from({length:4},(_,i)=>plus([root(i)],[root(-i)])),old=tr.slice(1).map(v=>minus(constPoly(2),v)),fresh=tr.map(v=>minus(plus([one],y),times(x,v))),pal=old.concat(fresh);
 const exc=[x,minus(y,[one])];for(let i=0;i<pal.length;i++)for(let j=0;j<i;j++)exc.push(minus(pal[i],pal[j]));const clean=f=>{let g=f;for(const h of exc)if(h.length>1&&g.length>1)g=without(g,h);return g;};
 const polys=old.map(l=>pal.map(t=>minus(times(y,l),t)).reduce(times,[one])),out=[];for(let i=0;i<3;i++)for(let j=0;j<i;j++)out.push({steps:[j+1,i+1],residual:pack(clean(gcd(polys[i],polys[j])))});return out;}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));
