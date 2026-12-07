'use strict';
const assert=require('node:assert/strict');
const {mod3,permitted}=require('./arithmetic.cjs');
const models=require('./models.json');
function nearSecantSolve(key,type,center=0,limit=1e7){
  const core=key.split('/').map(s=>[...s].reduce((m,c)=>m|(1<<parseInt(c,16)),0));
  const H=[3,12,48],groups=[];
  if(type===0){groups.push([7,1]);for(let h=0;h<3;h++)groups.push([1<<h,4]);}
  if(type===1){for(let y=0;y<3;y++)if(y!==center)groups.push([(1<<center)|(1<<y),1]);for(let y=0;y<3;y++)groups.push([1<<y,y===center?3:4]);}
  if(type===2){groups.push([3,1],[5,1],[6,1],[0,1],[1,3],[2,3],[4,3]);}
  const target=groups.map(a=>a[1]),opts=[],inc=Array.from({length:24},()=>[]);let n=0,cut=false,sol;
  for(let j=0;j<groups.length;j++){
    const sel=groups[j][0],h=H.reduce((s,u,i)=>(sel>>i&1)?s|u:s,0),
      need=3-[0,1,2].filter(i=>sel>>i&1).length;
    function rr(start,q,used,inds){if(q===need){if(!inds.length)return;const k=opts.length,b=inds.reduce((m,x)=>m|1<<x,0);
      opts.push({g:j,b});for(let i of inds)inc[i].push(k);return;}
      for(let i=start;i<24;i++)if(!(used&core[i]))rr(i+1,q+1,used|core[i],[...inds,i]);}
    rr(0,0,h,[]);
  }
  const counts=target.slice(),chosen=[];
  for(let j=0;j<groups.length;j++)if(groups[j][0]===7)counts[j]=0;
  function go(left){if(++n>limit){cut=true;return false;}if(!left){if(counts.some(x=>x))throw Error('unfilled');sol=chosen.map(i=>[groups[opts[i].g][0],opts[i].b]);if(type===0)sol.push([7,0]);return true;}
    let best=null,z=left;while(z){let bit=z&-z,i=31-Math.clz32(bit);z^=bit;const w=[];for(let k of inc[i]){const e=opts[k];if(counts[e.g]&&(e.b&left)===e.b)w.push(k);if(best&&w.length>=best.length)break;}if(!w.length)return false;if(!best||w.length<best.length)best=w;}
    for(let k of best){const e=opts[k];counts[e.g]--;chosen.push(k);if(go(left^e.b))return true;chosen.pop();counts[e.g]++;if(cut)return false;}return false;}
  go((1<<24)-1);return{nodes:n,cut,sol};
}

function makeNear(key,sol,models,rod=0){const U=key.split('/').map(s=>[...s].map(v=>parseInt(v,16))).concat([[0,1],[2,3],[4,5]]),aux=sol.map(([S,Q])=>Array.from({length:27},(_,i)=>i).filter(i=>i<24?Q>>i&1:S>>(i-24)&1)),D=U.length,star=U[rod].map(v=>U.flatMap((r,i)=>i!==rod&&r.includes(v)?[i]:[])),edges=[],pairs=[];for(let j=0;j<5;j++)for(let i=0;i<j;i++)edges.push([i,j]);const rad=require('./traces.cjs').geometry(models,0).factors;
 const keyDeg=V=>{let a=[0,0,0,0,0,0,0];for(let v of V)a[v]++;return a.join(',');},target=new Set;
 for(const L of models)for(let t=0;t<8192;t++){let d=new Uint8Array(13);for(const v of L)if(v.every(x=>t>>x&1))for(let x of v)d[x]++;target.add(keyDeg([...d].filter((_,i)=>t>>i&1)));}
 const rest=Array.from({length:28},()=>new Uint8Array(13)),deg=new Uint8Array(13),C=[],chosen=[];for(let i=26;i>=0;i--){rest[i].set(rest[i+1]);for(let x of U[i])rest[i][x]++;}
 for(let j=0;j<27;j++)for(let i=0;i<j;i++)if(i!==rod&&j!==rod)pairs.push([i,j]);const local=pairs.map(([i,j])=>{const v=star.findIndex(T=>T.includes(i)&&T.includes(j));if(v>=0){let a=star[v].indexOf(i),b=star[v].indexOf(j);return[v,edges.findIndex(t=>t.includes(a)&&t.includes(b))];}return aux.some(t=>t.includes(rod)&&t.includes(i)&&t.includes(j))?[3,0]:null;});
 function go(i,m){if(chosen.length>13)return;for(let j=0;j<13;j++)if(deg[j]===2&&!rest[i][j])return;if(i===27){const extra=aux.filter(q=>q.every(j=>m>>j&1)),dd=chosen.map(j=>U[j].filter(x=>deg[x]===3).length+extra.filter(t=>t.includes(j)).length);if(!target.has(keyDeg(dd)))return;
 const restrictions=star.map(S=>{const a=S.flatMap((n,i)=>m>>n&1?[i]:[]);return a.length?edges.findIndex(t=>t[0]===a[0]&&t[1]===a[1]):-1;});C.push({mask:m,restrictions,coordinates:pairs.flatMap(([a,b],j)=>(m>>a&1)&&(m>>b&1)?[j]:[])});return;}
 if(i!==rod)go(i+1,m);if(U[i].some(x=>deg[x]===3))return;for(let x of U[i])deg[x]++;chosen.push(i);go(i+1,m|(1<<i));chosen.pop();for(let x of U[i])deg[x]--;}
 go(0,0);return{stars:star,edge:edges,pairs,pairLocal:local,cols:C,factors:rad,aux,U};}
const k=require('./39-arc-profiles.json').profiles[0][0];
const secants=nearSecantSolve(k,0).sol;
const D=makeNear(k,secants,models,20), y=D.pairLocal.map(v=>v?0:1);
assert.equal(D.cols.length,1297);
for(let k=0;k<10648;k++)assert(mod3(D,permitted(D,k),y).k>=0);
console.log(JSON.stringify({traceMasks:1297,tested:10648,passingMod3:0}));
