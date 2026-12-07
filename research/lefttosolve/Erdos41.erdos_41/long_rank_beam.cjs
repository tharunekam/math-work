'use strict';
const {signedState,candidates}=require('./moving_signed_deadline_search.js');
function audit(row) {
  let s=new Set(),p=0,q=1;
  let gcd=(a,b)=>b?gcd(b,a%b):a;
  for(let i=0;i<row.length;i++) {
    if(i&&row[i]<=row[i-1])throw Error('unordered');
    if(row[i]*q>p*(i+1)**3){let d=(i+1)**3,g=gcd(row[i],d);p=row[i]/g;q=d/g;}
    for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
      let key=row[i]+row[j]+row[k];if(s.has(key))throw Error('collision');s.add(key);}
  }
  return {row,rank:row.length,price:[p,q],triples:s.size};
}
function search(seed,target,width,kind) {
  let pool=[{row:seed,p:audit(seed).price}],history=[];
  for(let r=seed.length+1;r<=target;r++){
    let all=[],den=r**3;
    for(let k=0;k<pool.length;k++) {
      let {row,p}=pool[k],xs=[];
      candidates(signedState(row),row.at(-1)+1,Math.ceil(2.8*den),x=>{if(xs.length<24)xs.push(x);});
      for(let x of xs) {
        let num=x*p[1]>p[0]*den?[x,den]:p,h=(Math.imul(x^(k+1)*97,2654435761)>>>0)/4294967296;
        let s=kind===0?Math.max(.9*num[0]/num[1],x/den)+.03*h:.3*num[0]/num[1]+.7*x/den+.09*h;
        all.push({row:[...row,x],p:num,s,k});
      }
    }
    if(!all.length)break;
    let best=all.reduce((a,b)=>a.p[0]*b.p[1]<=b.p[0]*a.p[1]?a:b);
    history.push(audit(best.row));
    all.sort((a,b)=>a.s-b.s);pool=[];let used=new Map();
    for(let cap of [2,4,8,24]){
      for(let a of all){if(pool.length===width)break;if(a.seen)continue;
        let usedBefore=used.get(a.k)||0;if(usedBefore>=cap)continue;
        a.seen=true;used.set(a.k,usedBefore+1);pool.push(a);
      }
      if(pool.length===width)break;
    }
  }
  return {seed,target,width,kind,history};
}
if(require.main===module){let [s,n,w,k]=process.argv.slice(2);console.log(JSON.stringify(search(s.split(',').map(Number),+n,+w,+k)));}
module.exports={search,audit};
