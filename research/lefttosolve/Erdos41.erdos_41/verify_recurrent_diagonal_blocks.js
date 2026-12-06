"use strict";
function ensure(x,e){if(!x)throw Error(e);}
function modSums(A,v) {
  const s=new Set();
  for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++)for(let h=0;h<=j;h++){
    const val=(A[i]+A[j]+A[h])%v;ensure(!s.has(val),"modular triple collision");s.add(val);
  }return s.size;
}
let state=773551;
function rand(k){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(k*state/4294967296);}
function holes(A,H){
  let h=0;
  for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(let l=0;l<j;l++){
    const a=A[i],b=A[j],c=A[l];
    for(const z of [a+b-c,a+c-b,b+c-a]) if(z>=0&&z<=H)h++;
  }return h;
}
let extensions=0,lifts=0,checkedModular=0,checkedInteger=0;
for(const q of [13,17,19,23,29,31,41,43]) {
  const old=q>39?[0,1,4,13]:[0,1,4],m=old.length,v=100*q**3,R=[];
  for(let u=0;u<q;u++)R.push(18*q**3+q+9*q*q*u+3*q*(u*u%q)+u**3%q);
  checkedModular+=modSums(old.concat(R),v);extensions++;
  for(let k=1;k<=5;k++) {
    const t=2*Math.floor(q/(2*k)),n=k*t,H=8**k*v,l=n/2,
      L=(n%2)?Math.floor(n/2)*(4*Math.floor(n/2)**2-Math.floor(n/2)-1)/2:l*(l-1)*(4*l-3)/2;
    let best=Infinity;
    for(let rep=0;rep<6;rep++) {
      const fresh=[];
      for(let i=0;i<n;i++){
        const j=Math.floor(i/t),right=i%2===1,Q=8**j;
        const r=(Q+rand(Q))*v+(right?(v-R[i])%v:R[i]);
        fresh.push(right?H-r:r);
      }
      const all=old.concat(fresh);
      checkedInteger+=modSums(all,4*H+1);
      const a=holes(fresh,H),b=holes(all,H);
      ensure(b<=a+3*m*all.length**2,"old-row overhead violated");
      best=Math.min(best,a);lifts++;
    }
    ensure((best-L)*k*k<=n**3,"finite grid bound failed");
  }
}
console.log(JSON.stringify({extensions,lifts,checkedModular,checkedInteger}));
