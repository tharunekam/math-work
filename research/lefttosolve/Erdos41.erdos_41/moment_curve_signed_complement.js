'use strict';

// Full enumeration of two unordered pairs, independent of the discriminant proof.
function checkCurve(p, extension=1, removed=[]) {
  const q=p**extension;
  if(extension!==1 && extension!==2)throw Error('only degree 1 or 2 in this regression');
  const mod=x=>(x%p+p)%p;
  const nonres=Array.from({length:p-1},(_,i)=>i+1)
    .find(x=>!Array.from({length:p},(_,i)=>i*i%p).includes(x));
  const add=(a,b)=>mod(a%p+b%p)+p*mod(Math.floor(a/p)+Math.floor(b/p));
  const neg=a=>mod(-a%p)+p*mod(-Math.floor(a/p));
  const mul=(a,b)=>mod((a%p)*(b%p)+nonres*Math.floor(a/p)*Math.floor(b/p))+
     p*mod((a%p)*Math.floor(b/p)+(b%p)*Math.floor(a/p));
  const plus=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>add(a,b)));
  const minus=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>add(a,neg(b))));
  const curve=Array.from({length:q},(_,t)=>[t,mul(t,t),mul(mul(t,t),t)]);
  const old=new Set(removed);
  const keep=curve.filter((_,i)=>!old.has(i));
  const pair=[];
  for(let i=0;i<keep.length;i++)for(let j=i;j<keep.length;j++){
    pair.push(keep[i].map((v,k)=>plus[v][keep[j][k]]));
  }
  const enc=(a,b,c)=>(a*q+b)*q+c;
  const seen=new Uint8Array(q**3);
  for(const a of pair)for(const b of pair)seen[enc(minus[a[0]][b[0]],minus[a[1]][b[1]],minus[a[2]][b[2]])]=1;
  const missing=new Set();
  for(let c=1;c<q;c++)missing.add(enc(0,0,c));
  if(q===5||q===7){
    if(removed.length)throw Error('use complete rows only in the two exceptional fields');
    for(let a=1;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
      if(mod(8*a*c-5*a**4-6*b*b)===0)missing.add(enc(a,b,c));
    }
  }else{
    if(removed.length && !(8*removed.length<q-3-2*Math.sqrt(q)))throw Error('outside deletion theorem');
    for(let i=0;i<q;i++)for(let j=0;j<q;j++)if(i!==j&&(old.has(i)||old.has(j)))
      missing.add(enc(...curve[i].map((v,k)=>minus[v][curve[j][k]])));
  }
  let total=0;for(let i=0;i<seen.length;i++){
    if(seen[i]===0)total++;
    if((seen[i]===0)!==missing.has(i))throw Error('complement disagreement at field '+q+' key '+i);
  }
  return {characteristic:p,degree:extension,q,removed,missing:total,occupied:q**3-total};
}
function run(){
  const fields=[[5,1],[7,1],[11,1],[13,1],[17,1],[19,1],[23,1],[29,1],[31,1],[5,2],[7,2]];
  const records=[];
  for(const [p,e] of fields){
    records.push(checkCurve(p,e));
    const q=p**e,count=Math.ceil((q-3-2*Math.sqrt(q))/8)-1;
    if(count>0){
      const removed=Array.from({length:count},(_,i)=>(i*3+1)%q);
      records.push(checkCurve(p,e,removed));
    }
  }
  return records;
}
if(typeof module!=='undefined' && require.main===module)console.log(JSON.stringify(run(),null,2));
