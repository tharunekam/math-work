'use strict';
function oldMap(a){
  const result=new Map();
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
    const d=a[j]-a[i];if(result.has(d))throw Error('repeated difference');
    result.set(d,[a[i],a[j]]);
  }
  return result;
}
function b3(a){
 const sums=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
  const s=a[i]+a[j]+a[k];if(sums.has(s))return false;sums.add(s);
 }return true;
}
const receipt={rows:0,outside:0,anchors:0,large:[]};
function small(a){
  const gap=oldMap(a);++receipt.rows;
  for(let x=-12;x<=36;++x){
    const anchors=a.filter(v=>v===x || gap.has(Math.abs(x-v)));
    if(!a.includes(x)){++receipt.outside;if(anchors.length>2)throw Error('three-anchor membership');}
    for(let i=0;i<anchors.length;i++)for(let j=i+1;j<anchors.length;j++){
      ++receipt.anchors;
      if(!a.includes(x)&&!a.includes(anchors[i]+anchors[j]-x))throw Error('two-anchor reflection');
    }
  }
  if(a.length>=5)return;
  for(let x=a[a.length-1]+1;x<=22;++x){const t=[...a,x];if(b3(t))small(t);}
}
small([0]);
for(const [n,kept,sign] of [[100,99,1n],[160,158,-1n],[256,252,1n]]){
  const a=Array.from({length:n},(_,i)=>4n**BigInt(i));
  const offset=4n**BigInt(n+1);
  const b=a.slice(n-kept).map(x=>offset+sign*x).sort((x,y)=>x<y?-1:1);
  const A=oldMap(a),B=oldMap(b),degree=new Map(a.map(x=>[x,0]));
  let e=0;for(const [d,[x,y]] of A)if(!B.has(d)){++e;degree.set(x,degree.get(x)+1);degree.set(y,degree.get(y)+1);}
  if(64*e>n*n)throw Error('test parameter outside theorem');
  const low=a.filter(x=>n*degree.get(x)<=8*e),anchor=[];
  for(const x of low)if(anchor.every(y=>B.has(x-y))){anchor.push(x);if(anchor.length===3)break;}
  if(anchor.length!==3)throw Error('missing anchor triangle');
  const [p,q,r]=anchor,[bp]=B.get(q-p),shift=p-bp;
  let C=new Set(b.map(x=>x+shift));
  if(!C.has(r))C=new Set([...C].map(x=>p+q-x));
  const k=a.filter(x=>!C.has(x)).length;
  if(k!==n-kept || n*k>24*e || k*(n-k-2)>e || e>k*n-k*(k+1)/2)throw Error('finite edit bounds');
  receipt.large.push({n,k,e,reflected:sign<0n});
}
console.log(JSON.stringify(receipt));

// Receipt: {"rows":789,"outside":35758,"anchors":21969,"large":[{"n":100,"k":1,"e":99,"reflected":false},{"n":160,"k":2,"e":317,"reflected":true},{"n":256,"k":4,"e":1014,"reflected":false}]}
