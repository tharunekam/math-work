function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}


function selmerMatrix(ps){
 const k=ps.reduce((a,p)=>a*p,1);
 function power(n,e,p){let a=1;while(e){if(e%2)a=a*n%p;n=n*n%p;e=Math.floor(e/2);}return a;}
 const A=[];
 for(const q of ps){if(q%3!==1)continue;let rho=2;while(rho<q&&(rho*rho+rho+1)%q)rho++;const row=ps.map(p=>{if(q===p)return 0;const x=power(p%q,(q-1)/3,q);return x===1?0:x===rho?1:x===rho*rho%q?2:(()=>{throw Error("not a cubic character");})();});row[ps.indexOf(q)]=(3-row.reduce((a,b)=>a+b,0)%3)%3;A.push(row);}
 if(k%9===1||k%9===8){const chars={1:0,8:0,2:1,7:1,4:2,5:2};A.push(ps.map(p=>chars[p%9]));}
 const E=A.map(r=>r.slice()),norm=v=>(v%3+3)%3;let rank=0;for(let c=0;c<ps.length;c++){const pivot=E.findIndex((v,i)=>i>=rank&&v[c]);if(pivot<0)continue;[E[pivot],E[rank]]=[E[rank],E[pivot]];const t=E[rank][c];E[rank]=E[rank].map(x=>norm(t*x));for(let i=0;i<E.length;i++){if(i===rank)continue;const t=E[i][c];E[i]=E[i].map((x,j)=>norm(x-t*E[rank][j]));}rank++;}
 return {k,mod9:k%9,matrix:A,rref:E,rank,upper:ps.length+A.length-2*rank-1};
}

function directCurve(d,c,pairs){
 const D=BigInt(d),C=BigInt(c),k=D/C**3n,B=-432n*k*k;
 const basis=pairs.map(([a,b])=>{let A=BigInt(a),U=BigInt(b),xd=(U-A)*C*C,yd=(U-A)*C**3n;return [12n*D,xd,36n*D*(U+A),yd];});
 const heights=basis.map(([xn,xd])=>{let g=gcdBig(xn,xd);let x=xn/g,y=xd/g;
 for(let i=0;i<3;i++){let u=x**4n-8n*B*x*y**3n,v=4n*y*(x**3n+B*y**3n),g=gcdBig(u,v);x=u/g;y=v/g;}return (x>y?x:y).toString(2).length;});
 return {k,basis,B,heights};
}
function directPrime(d,c,pairs,ell){
 const {basis,B}=directCurve(d,c,pairs),res=[];let live=Array.from({length:ell*ell},(_,i)=>i),torsG=0,torsionEvidence=[];
 for(const p of primeList(3000)){
 const P=BigInt(p);if(p<5||B%P===0n||basis.some(t=>t[1]%P===0n||t[3]%P===0n))continue;
 const mod=v=>(v%p+p)%p,inv=new Uint32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
 function add(U,V){if(U===-1)return V;if(V===-1)return U;const x=Math.floor(U/p),y=U%p,u=Math.floor(V/p),v=V%p;if(x===u&&mod(y+v)===0)return -1;
 const s=x===u?mod(mod(3*x*x)*inv[mod(2*y)]):mod((v-y)*inv[mod(u-x)]),X=mod(s*s-x-u);return X*p+mod(s*(x-X)-y);}
 function mul(U,n){let V=-1;while(n){if(n%2)V=add(V,U);n=Math.floor(n/2);if(n)U=add(U,U);}return V;}
 const b=Number(B%P),ys=Array.from({length:p},()=>[]);for(let y=0;y<p;y++)ys[y*y%p].push(y);const pts=[-1];for(let x=0;x<p;x++)for(let y of ys[mod(x*x%p*x+b)])pts.push(x*p+y);
 const size=pts.length;if(torsG!==1&&gcdNumber(torsG,size)!==torsG){torsG=gcdNumber(torsG,size);torsionEvidence.push([p,size]);}if(!torsG){torsG=size;torsionEvidence.push([p,size]);}
 if(size%ell===0&&live.length>1){
 const div=new Set(pts.map(U=>mul(U,ell))),gen=basis.map(([a,b,c,d])=>mod(Number(a%P)*inv[Number(b%P)])*p+mod(Number(c%P)*inv[Number(d%P)])),m=gen.map(U=>Array.from({length:ell},(_,i)=>mul(U,i)));
 const next=live.filter(j=>div.has(add(m[0][j%ell],m[1][Math.floor(j/ell)])));if(next.length<live.length){res.push({p,size,multiples:div.size,survivors:next});live=next;}
 }if(live.length===1&&torsG===1)break;
 if(p>999&&torsG>1&&live.length===1)break;
 }return {ell,live,torsG,torsionEvidence,res};
}

const inputs=[[721,1,[[2,9],[15,16]],[7,103]],[35929,1,[[2,33],[15,34]],[19,31,61]],[35208,6,[[9,33],[16,34]],[163]]];
const result=inputs.map(([d,c,pairs,ps])=>{const rank=selmerMatrix(ps),{k,heights}=directCurve(d,c,pairs);if(rank.k!==Number(k)||rank.upper!==2||heights.some(t=>35*t+28>=8320))throw Error("rank or height");const saturation=[2,3].map(l=>directPrime(d,c,pairs,l));if(saturation.some(t=>t.live.join()!=="0"||t.torsG!==3))throw Error("local checks");return {d,c,pairs,rank,heights,saturation};});
console.log(JSON.stringify(result,null,2));