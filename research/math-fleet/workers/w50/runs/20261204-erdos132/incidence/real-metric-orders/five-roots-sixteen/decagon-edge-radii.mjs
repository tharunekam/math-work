function decagonIntervals(){
 const S=1000000000000n;
 const ints=(a,b=a)=>[BigInt(a)*S,BigInt(b)*S],neg=a=>[-a[1],-a[0]],plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>plus(a,neg(b));
 const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ceil=(a,b)=>-floor(-a,b);
 function mult(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].sort((x,y)=>x<y?-1:x>y?1:0);return [floor(v[0],S),ceil(v[3],S)]}
 const div=(a,k)=>[floor(a[0],BigInt(k)),ceil(a[1],BigInt(k))];
 function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
 function sqrt(a){if(a[1]<0n)return null;const l=isqrt((a[0]<0n?0n:a[0])*S),x=a[1]*S,r=isqrt(x);return [l,r*r===x?r:r+1n]}
 const common=(a,b)=>a[0]<=b[1]&&b[0]<=a[1],Z=ints(0),I=ints(1),two=ints(2),s5=sqrt(ints(5));
 const a=sqrt(div(plus(ints(5),s5),8)),b=sqrt(div(minus(ints(5),s5),8)),c=[a,b,Z,neg(b),neg(a)];
 const old=[div(minus(ints(3),s5),2),div(minus(ints(5),s5),2),div(plus(ints(3),s5),2),div(plus(ints(5),s5),2)];
 const V=r=>c.map(z=>minus(plus(I,mult(r,r)),mult(two,mult(z,r))));
 const rows=[];let rootsTested=0;
 for(let j=0;j<5;j++)for(let h=0;h<4;h++){
  const d=minus(plus(mult(c[j],c[j]),old[h]),I),v=sqrt(d);if(v===null)continue;
  for(let e of [-1,1]){rootsTested++;const r=plus(c[j],e===1?v:neg(v));if(r[1]<=0n)continue;const values=V(r);if(values[4][0]>4n*S)continue;
   if(r[0]<=0n)throw Error('positive ambiguous');const overlaps=[];for(let i=0;i<5;i++)for(let t=0;t<4;t++)if(common(values[i],old[t]))overlaps.push([i,t]);
   if(JSON.stringify(overlaps)!==JSON.stringify([[j,h]]))throw Error('unexpected old hits');
   rows.push({j,h,e,r,values,newValues:values.filter((_,i)=>i!==j)});
  }
 }
 rows.sort((x,y)=>x.r[0]<y.r[0]?-1:1);
 const meetings=[];for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){if(common(rows[i].r,rows[j].r))throw Error('overlap radii');
 const upper=rows[i].newValues.filter(a=>rows[j].newValues.some(b=>common(a,b))).length;if(upper>=3)throw Error('overlap too large');meetings.push({i,j,upper})}
 const shapeChecks=[];const increasing=c.slice().reverse();for(let i=0;i<5;i++)for(let j=0;j<i;j++){const X=increasing.filter((_,k)=>k!==i),Y=increasing.filter((_,k)=>k!==j),dx=minus(X[3],X[0]),dy=minus(Y[3],Y[0]);
 const det=[1,2].map(k=>minus(mult(minus(X[k],X[0]),dy),mult(minus(Y[k],Y[0]),dx)));
 if(det.every(v=>common(v,Z)))throw Error('shape collision');shapeChecks.push({i,j,det})}
 if(rows.length!==7)throw Error('unexpected row count');
 return {scale:S,sqrt5:s5,cos:c,old,rootsTested,rows,meetings,shapeChecks};
}
console.log(JSON.stringify(decagonIntervals(),(_,v)=>typeof v==="bigint"?String(v):v,2));
