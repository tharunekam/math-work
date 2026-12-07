function verifyAtomFloor(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function rat(n,d=1n){if(Array.isArray(n))return n;n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n<0n?-n:n,d);return[n/g,d/g];}
 function add(x,y){x=rat(x);y=rat(y);return rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);}
 function mul(x,y){x=rat(x);y=rat(y);return rat(x[0]*y[0],x[1]*y[1]);}
 function sub(x,y){return add(x,mul(-1,y));}const pow=(x,k)=>k===0?rat(1):mul(x,pow(x,k-1)),div=(x,y)=>mul(x,rat(rat(y)[1],rat(y)[0]));
 const s=rat(61,250),K=mul(8,s),g=sub(div(K,2),div(pow(K,2),12)),A=mul(g,sub(1,div(K,6))),B=add(div(pow(K,2),144),div(mul(g,sub(K,g)),12)),C=div(mul(K,g),6),base=sub(sub(div(K,2),div(pow(K,2),36)),1);
 let min=null,leaves=0,counts=[];
 function mark(q){if(q[0]<=0n)throw Error("nonpositive coefficient");if(!min||sub(q,min)[0]<0n)min=q;}
 const single=add(base,add(A,B));mark(single);
 for(let n=2;n<=5;n++){const a=n-1,H=sub(1,mul(a,s)),prev=leaves;
  function f(z){const h=sub(1,z),s2=add(div(pow(h,2),a),pow(z,2)),s3=add(div(pow(h,3),a*a),pow(z,3)),mix=add(mul(a*(a-1)/2,pow(s,3)),mul(h,pow(z,2)));return add(base,add(mul(A,s2),add(mul(B,s3),mul(C,mix))));}
  function visit(l,h,depth){const b0=f(l),b3=f(h),x=sub(sub(mul(27,f(div(add(mul(2,l),h),3))),mul(8,b0)),b3),y=sub(sub(mul(27,f(div(add(l,mul(2,h)),3))),b0),mul(8,b3)),bs=[b0,div(sub(mul(2,x),y),18),div(sub(mul(2,y),x),18),b3];
   if(bs.every(b=>b[0]>0n)){for(let v of bs)mark(v);leaves++;return;}if(depth>=12)throw Error("unresolved");const m=div(add(l,h),2);visit(l,m,depth+1);visit(m,h,depth+1);}
  visit(rat(0),H,0);counts.push([n,leaves-prev]);
 }
 return {minimum_atom_to_t:["61","250"],K:K.map(String),gamma:g.map(String),stationary_scale_assumption:false,one_interval_margin:single.map(String),Bernstein_leaf_counts:counts,strict_coefficients:1+4*leaves,minimum_exact_coefficient:min.map(String)};
}

console.log(JSON.stringify(verifyAtomFloor(), null, 2));
