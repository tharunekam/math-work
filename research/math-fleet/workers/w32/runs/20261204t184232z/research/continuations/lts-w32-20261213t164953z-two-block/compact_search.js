function compactSearch(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 function factors(n){let out=[];for(let p=2;p*p<=n;p++)if(n%p===0){n/=p;out.push(p);if(n%p===0)return []}if(n>1)out.push(n);return out}
 const rows=[];let decoderChecks=0, collisions=0;
 for(const q of [4,6,8,10,12]){
  const s=q-1;
  for(let a=1;a<2*s;a++)for(let b=1;b<=a;b++){
   let P=a*a+b*b;if(!(2*s*s<P&&P<4*s*s&&(a+b)%2&&gcd(a,b)===1))continue;
   let fs=factors(P);if(fs.length<2||!fs.every(p=>p%4===1))continue;
   const V=new Set(),D=new Map(),m=2*s-a-b;
   for(let x=-s;x<=s;x++)for(let y=-s;y<=s;y++)for(let u=-s;u<=s;u++)for(let v=-s;v<=s;v++)if((x+y+u+v)%2){
    const X=a*x-b*y+a*u+b*v,Y=a*y+b*x+a*v-b*u,L=X*X+Y*Y,H=[x*u+y*v,y*u-x*v],E=x*x+y*y+u*u+v*v;
    if(L!==P*E+2*((a*a-b*b)*H[0]-2*a*b*H[1]))throw Error("label");
    if(D.has(L)){const [h,k]=D.get(L),dx=H[0]-h,dy=H[1]-k;if((a*dx-b*dy)%P||(b*dx+a*dy)%P)throw Error("congruence");collisions++}else D.set(L,H);
    V.add(X+","+Y);decoderChecks++;
   }
   const cap=Math.max(0,m)**2*P,r=Math.floor(Math.sqrt(cap)),DL=new Set();let count=0;
   for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++){let L=x*x+y*y;if((x+y)%2&&L<=cap){if(!V.has(x+","+y))throw Error("missing disk vector");DL.add(L);count++}}
   rows.push({q,a,b,P,primes:fs,m,K:D.size,V:V.size,disk_vectors:count,disk_labels:DL.size});
  }
 }
 return {rows,decoderChecks,collisions};
}
console.log(JSON.stringify(compactSearch().rows));
