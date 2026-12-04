function gf(k,mod){
 const p=5,N=p**k;
 const digits=n=>{const a=[];for(let i=0;i<k;i++){a.push(n%p);n=Math.floor(n/p);}return a;};
 const pack=a=>a.reduceRight((s,x)=>s*p+(x%p+p)%p,0);
 const add=(x,y)=>pack(digits(x).map((a,i)=>a+digits(y)[i]));
 const neg=x=>pack(digits(x).map(a=>-a));
 const mul=(x,y)=>{const a=digits(x),b=digits(y),c=Array(2*k-1).fill(0);for(let i=0;i<k;i++)for(let j=0;j<k;j++)c[i+j]+=a[i]*b[j];for(let i=c.length-1;i>=k;i--){const z=(c[i]%p+p)%p;for(let j=0;j<k;j++)c[i-k+j]-=z*mod[j];c[i]=0;}return pack(c.slice(0,k));};
 const pow=(x,n)=>{let z=1;while(n){if(n&1)z=mul(z,x);x=mul(x,x);n=Math.floor(n/2);}return z;};
 for(let a=1;a<N;a++)if(pow(a,N-1)!==1)throw Error("Not field at "+k+"/"+a);
 let ncurve=1,zeros=0;
 for(let a=0;a<N;a++){const f=add(pow(a,9),neg(a));if(f===0){ncurve++;zeros++;}else{const s=pow(f,(N-1)/2);if(s===1)ncurve+=2;else if(s!==4)throw Error("bad character");}}
 return{k,p,q:N,modulus:[...mod,1],all_nonzero_fermat_checked:true,points:ncurve,trace:N+1-ncurve,finite_zeros:zeros};
}
const rows=[gf(1,[0]),gf(2,[2,0]),gf(3,[1,1,0]),gf(4,[2,0,0,0])];
const expected=[6,26,126,426];
for(let i=0;i<4;i++)if(rows[i].points!==expected[i])throw Error("Unexpected point count");
let e=1;for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(((y*y-x*x*x+x)%5+5)%5===0)e++;
if(e!==8)throw Error("Unexpected elliptic point count");
const receipt={rows,E1_F5_points:e,E1_trace:6-e,genus4_L_polynomial:[1,0,0,0,-50,0,0,0,625],factorization:"(1-25*T^4)^2",not_a_lean_checker:true};
if(typeof console!=="undefined")console.log(JSON.stringify(receipt,null,2));
