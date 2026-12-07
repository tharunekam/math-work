'use strict';

const {tangent,columnWeights}=require('../../four-block-certificate.js');
const {logBounds}=require('../../tangent.js');
const n=30,cutoff=160,groups=[10,5,5,10];
const natural='52058864326002432349151351509732784481597002709158000230137856';
const labels=Array.from({length:n-1},(_,i)=>i+1);
const floor=(a,b)=>a/b-(a%b<0n?1n:0n);
const factorial=m=>{let q=1n;for(let i=2n;i<=BigInt(m);i++)q*=i;return q;};

function plane(f) {
  const weights=columnWeights(f),r=tangent(f,weights,groups,natural);
  if(r.status!=='bound')throw Error('stock tangent '+r.status);
  const S=1000000000n,U=1n<<70n;
  const base=Number(floor(S*logBounds(...r.base)[0],U));
  const costs=f.map((v,d)=>f.map((_,j)=>{
    if(!d||!j)return 0;
    const [a,b]=r.contributions[d];
    return Number(floor(S*a*logBounds(BigInt(j),BigInt(v))[0],U*b));
  }));
  if(!Number.isSafeInteger(Math.abs(base)+n*Math.max(...costs.flat().map(Math.abs))))throw Error('integer price range');
  return {base,costs};
}
function remaining(pre){return labels.filter(x=>!pre.includes(x));}
function minimumEnergy(pre,free){return [...pre,...free].reduce((s,x,i)=>s+(x-i-1)**2,0);}

// Sweep the free labels from the last position. Choosing j introduces
// one inversion of weight l-j for each larger free label l. The fixed
// prefix contributes the same starting energy to every such completion.
function sweep(pre,free,firstEnergy,P) {
  const cap=(cutoff-firstEnergy)/2,m=free.length,bits=free.map((_,i)=>1n<<BigInt(i));
  const initial=Array(cap+1).fill(P?Infinity:0n);
  initial[0]=P?pre.reduce((s,j,i)=>s+P.costs[i+1][j],P.base):1n;
  let layer=new Map([[(1n<<BigInt(m))-1n,{lo:0,v:initial}]]);
  for(let width=m;width>0;width--) {
    const next=new Map(),row=pre.length+width;
    for(const [mask,state] of layer) {
      let ct=0,sum=0;
      for(let j=m-1;j>=0;j--) {
        if(!(mask&bits[j]))continue;
        const add=sum-ct*free[j];
        if(state.lo+add>cap)break;
        const key=mask^bits[j];
        let dest=next.get(key);
        if(!dest){dest={lo:cap+1,v:Array(cap+1).fill(P?Infinity:0n)};next.set(key,dest);}
        dest.lo=Math.min(dest.lo,state.lo+add);
        for(let a=state.lo;a+add<=cap;a++) {
          if(P)dest.v[a+add]=Math.min(dest.v[a+add],state.v[a]+P.costs[row][free[j]]);
          else dest.v[a+add]+=state.v[a];
        }
        ct++;sum+=free[j];
      }
    }
    layer=next;
  }
  return layer.get(0n).v;
}
function checkCase(root,maxPlanes=150) {
  const bank=[],certificates=[];let total=0n,low=0n,reflected=0,visited=0;
  function visit(pre,parent=-1) {
    visited++;
    const free=remaining(pre),energy=minimumEnergy(pre,free);
    if(energy>cutoff){total+=factorial(free.length);reflected++;return;}
    function attempt(i) {
      const costs=sweep(pre,free,energy,bank[i]);
      if(costs.some((v,k)=>Number.isFinite(v)&&BigInt(v)*256n*900n<=BigInt(energy+2*k)*1000000000n))return false;
      const counts=sweep(pre,free,energy,null);
      const count=counts.reduce((s,x)=>s+x,0n);
      if(costs.some((v,k)=>Number.isFinite(v)!==(counts[k]>0n)))throw Error('energy support mismatch');
      total+=factorial(free.length);low+=count;
      certificates.push({prefix:pre,reference:i,minimum:Math.min(...costs),low:String(count)});
      return true;
    }
    if(parent>=0&&attempt(parent))return;
    for(let i=0;i<bank.length;i++)if(i!==parent&&attempt(i))return;
    if(bank.length===maxPlanes)throw Error('plane budget reached at '+pre.join(','));
    const f=[0,...pre,...free];bank.push(plane(f));const i=bank.length-1;
    if(attempt(i))return;
    if(!free.length)throw Error('no positive lower bound at '+pre.join(','));
    for(const j of free)visit([...pre,j],i);
  }
  visit(root);
  if(total!==factorial(labels.length-root.length))throw Error('incomplete factorial cover');
  const free=remaining(root),E=minimumEnergy(root,free);
  const allLow=E>cutoff?0n:sweep(root,free,E,null).reduce((s,x)=>s+x,0n);
  if(low!==allLow)throw Error('unreconciled low permutations');
  return {n,prefix:root,firstEnergy:E,cutoff,visited,reflected,planes:bank.length,priced:certificates.length,low:String(low),total:String(total),certificates};
}
function run(){return [12,13,14,15,16].map(j=>checkCase([3,j]));}
module.exports={plane,sweep,checkCase,run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
