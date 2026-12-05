function torus3(m,a,c,which=3){
 const M=(1n<<BigInt(m))-1n,E=Array.from({length:m},(_,i)=>1n<<BigInt(i));let H0=new Set(),H1=new Set([0]);function flip(S,x){if(S.has(x))S.delete(x);else S.add(x)}
 for(let i=2;i<=which;i++){let h=new Set(H1);for(let x of H0)flip(h,x+1);H0=H1;H1=h}
 const b=E[a]+E[c],h=((b-BigInt(which))*E[m-1]%M+M)%M;
 const U=new Set(),V=new Set();for(let pos=0;pos<m;pos+=2)for(let t of H1)flip(U,((h+BigInt(t))*E[pos])%M);
 for(let x of U)V.add(x*2n%M);const I=new Set(U);for(let y of V)flip(I,y);
 for(let x of U)for(let y of V)flip(I,(x+y)%M);
 function coeff(v){let count=0;for(let e of E){let k=(v-e+M)%M;if(I.has(k))count++}return count%2}
 let tlist=[h+1n,h+2n,h+3n,h+4n,1n,2n,3n,4n,5n];for(let [i,t] of tlist.entries())if(coeff(t%M))return {method:'direct',i,v:String(t%M)};
 for(let v of I){let t=(v+1n)%M;if(coeff(t))return {method:'support',v:String(t)}}
 return {method:'zero'};
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function run(){const sizes=[6,10,14,18,22,26,34,38],report=[];for(let m of sizes){let data={};for(let r=3;r<=31;r+=2){if(gcd(r,Number((1n<<BigInt(m))%BigInt(r))+1)!==1)continue;let positive=0,exception=[];for(let a=0;a<m;a++)for(let c=a+2;c<m;c+=2){if(gcd(c-a,m)!==2)continue;const z=torus3(m,a,c,r);if(z.method==='zero')exception.push([a,c]);else positive++}data[r]={nonzero:positive,remaining:exception}}report.push({half_degree:m,rows:data})}return report}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
