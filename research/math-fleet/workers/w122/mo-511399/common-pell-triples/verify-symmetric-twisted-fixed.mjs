function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }

function squarefreeSmall(n){for(let p=2;p*p<=n;p++)if(n%(p*p)===0)return false;return true;}

function inverseSmall(a,n){let b=n,u=1,v=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}return a===1?(u%n+n)%n:0;}
function symFast(maxr){const st={m:0,coprime:0,Apos:0,tests:0,unit:0,ds:0,fixed:0},rows=[];function root(n){if(n<=9007199254740991n){const y=Math.round(Math.sqrt(Number(n)));return BigInt(y)**2n===n?BigInt(y):null;}const y=isqrt(n);return y*y===n?y:null;}
for(let r=2;r<=maxr;r++){const h=r*r;for(let m=1;m<r;m++){st.m++;const L=inverseSmall((m*m)%h,h);if(!L)continue;st.coprime++;const A=(L*m*m-1)/h;if(!A)continue;st.Apos++;const tmax=Math.min(2*m,Math.floor(h/L));let entry=null;for(let t=1;t<=tmax;t++){if((2*m)%t||!inverseSmall(t,h))continue;st.tests++;const u=root(1n+BigInt(A)*BigInt(L)*BigInt(t)**2n);if(u===null)continue;entry={t,u:String(u)};break;}if(!entry)continue;st.unit++;for(let d=1;d*m*m<h;d++){if(L%d||!squarefreeSmall(d))continue;st.ds++;const B=L/d;if(B<=A)continue;if(root(BigInt(B-A)*(1n+BigInt(B)*BigInt(h)))===null)continue;st.fixed++;rows.push({r,h,m,q:d*m*m,s:h-d*m*m,A,B,d,...entry});}}}
return {maxr,stats:st,rows};}
const result=symFast(6000);
console.log(JSON.stringify(result,null,2));
