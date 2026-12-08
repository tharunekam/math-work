'use strict';
function modelZeroProject(K,A,F){
  const bin=A.collisionFactors(K.H), vertical=bin.vertical.map(n=>[ -1n,...Array(n-1).fill(0n),1n ]),strip=p=>A.stripVertical(p,vertical);
  const key=p=>p.map(String).join(','),der=p=>p.slice(1).map((c,i)=>BigInt(i+1)*c);
  function exact(p,f){if(!p.length)return [];if(f.length===1)return p;const a=p.slice(),q=Array(a.length-f.length+1).fill(0n);for(let i=q.length-1;i>=0;i--){const t=a[i+f.length-1],l=f.at(-1);if(t%l)throw Error('nonintegral exact quotient');q[i]=t/l;if(q[i])for(let j=0;j<f.length;j++)a[i+j]-=q[i]*f[j];}if(a.some(Boolean))throw Error('inexact polynomial content');return q;}
  const sf=p=>{p=strip(p);if(p.length<2)return p;return F.quo(p,F.gcd(p,der(p)));};
  function prepare(p){const rows=A.saturate(K.rect(p),bin.horizontal);if(!rows.length)return {all:true};const c=A.arrayContent(rows),special=sf(c);return {p:rows.map(x=>exact(x,c)),special};}
  function uniq(arr){return [...new Map(arr.filter(f=>f.length>1).map(f=>[key(f),f])).values()];}
  function intersect(a,b){if(a===null)return b;if(b===null)return a;return uniq(a.flatMap(p=>b.map(q=>F.gcd(p,q))));}
  function solve(i,j,k){
    const z=K.build(i,j,k);if(!z.off.size)return {alwaysOnCircle:true,polys:[]};
    const f=prepare(z.r);if(f.all)throw Error('generic off-circle radial identity');let bank=null,stats=[];
    if(f.p.length>1)for(const tests of z.tests){
      let union=[];for(const test of tests){const t=prepare(test);if(t.all){union=null;break;}const res=t.p.length===1?[1n]:A.resultant(f.p,t.p);if(!res.length){union=null;break;}union.push(sf(res),t.special);}
      bank=intersect(bank,union===null?null:uniq(union));stats.push(union===null?-1:uniq(union).length);if(bank!==null&&!bank.length)break;
    }else bank=[];
    return {stats,polys:bank===null?null:uniq([f.special,...bank]).map(key)};
  }
  return {solve,prepare,sf,uniq,intersect,exact,strip};
}
module.exports={modelZeroProject};
