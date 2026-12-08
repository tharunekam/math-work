function compute(){
 const W=360360,L=720720,S=[1,2,3,4,5,6,8,9,10,12,18,20,24];
 const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
 const P=[];for(let p=17;p<=L+1;p++)if(L%(p-1)===0&&prime(p))P.push(p);
 function tag(p,x){
  let z=S.some(j=>(x-1-j)%p===0),o=S.some(j=>(x-2-j)%p===0);
  if(z&&o)return null;let a=[0,0,0,0,0,0,0,0];
  if(x===15%p){if(z||o)throw Error("A14 flag");a[p>24?1:2]=1;}
  else if(x===17%p){if(z||o)throw Error("A16 flag");a[3]=1;}
  else {a[0]=+z;if(p>24){if(x===8||x===9)a[4]=1;if(x===12||x===13)a[5]=1;if(x===14)a[6]=1;if(x===22)a[7]=1;}}
  return a;
 }
 function census(d,ext){
  let states=new Map([["0,0,0,0,0,0,0,0",1n]]);
  for(const p of P){
   let hist=new Map;
   for(let a=1;a<p;a++){let x=1;for(let i=0;i<d;i++)x=x*a%p;let t=tag(p,x);if(t===null)continue;if(!ext){t[2]+=t[1];t[1]=0;t.fill(0,4);}let key=t.join(",");hist.set(key,(hist.get(key)||0n)+1n);}
   let h=[...hist].map(([k,v])=>[k.split(",").map(Number),v]),next=new Map;
   for(let [k,v] of states){let s=k.split(",").map(Number);for(let [t,w] of h){let u=s.map((x,i)=>x+t[i]);let [m,l,a,b,c7,c11,c13,c21]=u;
    if(m+Math.max(0,l+a-1)+Math.max(0,b-1)>d)continue;
    if(ext&&(c7>1||c11>1||c21>1||c13+Math.max(0,l-1)>1))continue;
    let key=u.join(",");next.set(key,(next.get(key)||0n)+v*w);
   }}states=next;
  }return [...states.values()].reduce((a,b)=>a+b,0n);
 }
 let rows=[];for(let d=1;d<=8;d++){let a=census(d,false),b=census(d,true);rows.push({d,excluded:String(a-b),new:String(b),prior:String(a)});}
 let ell=1081686125521;if(!prime(ell)||ell%L!==1||ell%31!==8||ell%37!==8)throw Error("seed");
 let A14=[],A16=[],mandatory=[],forced_hits={"7":[],"11":[],"13":[],"21":[]};
 for(let p of [...P].reverse()){let x=ell%p,t=tag(p,x);if(!x||t===null)throw Error("seed double");if(t[0])mandatory.push(p);if(t[1]||t[2])A14.push(p);if(t[3])A16.push(p);[7,11,13,21].forEach((j,i)=>{if(t[i+4])forced_hits[j].push(p);});}
 let seed={A14,A16,ell,forced_hits,k:1308,mandatory,trial_bound:Math.floor(Math.sqrt(ell))};
 return {P:P.length,rows,seed,total:String(P.reduce((a,p)=>a*BigInt(p-1),1n))};
}
console.log(JSON.stringify(compute()));
