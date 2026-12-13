// Exact W160 gap and affine-fill audit. Usage: node verify-affine-fill.mjs ResidualPairs.lean separate-deficits.json chain-segments.json > affine-fill.json
import {readFileSync} from 'node:fs';
function audit(src,cert,chain){
 const fail=m=>{throw Error(m)},sum=v=>v.reduce((s,x)=>s+x,0n),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a},reduce=(p,d)=>{let g=gcd(p,d);return [p/g,d/g]},K=1000000n;
 const rows=src.split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3).map(s=>s.match(/\d+/g).map(BigInt));
 if(rows.length!==524||cert.rows.length!==524||cert.denominator!==Number(K)||chain.stalls.length!==792)fail("shape");
 const caps=rows.map(([n,...t],i)=>{if(t.length!==32||2n*sum(t.slice(0,16))!==n||2n*sum(t.slice(16))!==n||BigInt(cert.rows[i].n)!==n)fail("mass");return t.slice(0,16).map((x,h)=>x+t[h+16])});
 const regs=[];for(let i=0;i<rows.length;i++)for(let z=0;z<2;z++){let c=z?cert.rows[i].right:cert.rows[i].left;if(c.usable)regs.push({i,z,n:rows[i][0],t:rows[i].slice(1+16*z,17+16*z),q:BigInt(c.deficitUnits)})}
 if(regs.length!==1042)fail("usable");
 function edge(i,j){if(i>j)return edge(j,i);if(j<8)return j-i>=3&&j-i<=5;if(i<8){let t=j-8;return ((t===0||t===3)&&i<3)||((t===4||t===1)&&i>=3&&i<6)||((t===2||t===5)&&i>=6)}let a=i-8,b=j-8;return (a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(b===6&&[0,4,2].includes(a))||(b===7&&[3,1,5,6].includes(a))}
 const edges=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(edge(i,j))edges.push([i,j]);if(edges.length!==41)fail("edges");
 const energy=(u,v)=>sum(edges.map(([i,j])=>u[i]*v[j]+u[j]*v[i]));
 // Proportional fill from t/n into capacity w/m. f=min(t/n,w/m);
 // s=f+(1/2-|f|)/(1-|f|)*(w/m-f).
 function fill(i,z,w,m){
  let [n,...t]=rows[i];t=t.slice(z*16,z*16+16);const f=t.map((x,h)=>x*m<w[h]*n?x*m:w[h]*n),L=n*m,F=sum(f);
  const a=L-2n*F,b=2n*(L-F),D=L*b;
  const u=f.map((x,h)=>b*x+a*(w[h]*n-x));
  if(a<0n||b<=0n||2n*sum(u)!==D||u.some((x,h)=>x<0n||x*m>w[h]*D))fail("fill");
  const g=u.reduce((v,x)=>gcd(v,x),D),v=u.map(x=>x/g),den=D/g;
  return {i,z,v,den,E:energy(v,v)};
 }
 function covers(a,b){
  let D=a.den*b.den,U=a.v.map(x=>x*b.den),V=b.v.map(x=>x*a.den),E0=a.E*b.den*b.den,E1=b.E*a.den*a.den,C=energy(U,V),A=2n*C-E0-E1;
  if(25n*E0>D*D||25n*E1>D*D)return false;
  if(C<=E0||C<=E1)return true; // maximum at an endpoint
  return 25n*(E0*A+(C-E0)**2n)<=D*D*A;
 }
 let gaps=[],positive=[],gapPositive=0,checks=0,maxDen=0n,seen=new Set();
 for(const [j,k,grid,p0,d0] of chain.stalls){
  if(j>=k||seen.has(j+":"+k))fail("duplicate");seen.add(j+":"+k);
  let [p,d]=reduce(BigInt(p0),BigInt(d0)),m=rows[j][0],l=rows[k][0];if(p<0n||p>=d)fail("stall range");
  let rp=1n,rd=1n;
  for(const {n,t,q} of regs){
   let v=0n,s=0n,Q=q*n*m*l;
   for(let h=0;h<16;h++){let a=K*(t[h]*m-caps[j][h]*n)*l,b=K*(t[h]*l-caps[k][h]*n)*m,delta=b-a,x=a*d+delta*p;if(x>0n||(x===0n&&delta>0n)){v+=x;s+=delta}}
   let margin=v-Q*d;
   // A feasible region at the stall must have a strictly positive right derivative.
   if(margin<0n||(margin===0n&&s<=0n))fail("region can advance at "+j+","+k);
   if(margin>0n&&s<0n){let np=p*(-s)+margin,nd=d*(-s);if(np*rd<rp*nd){[rp,rd]=reduce(np,nd)}}
  }
  let [gp,gd]=reduce(p*rd+rp*d,2n*d*rd);
  if(gp*d<=p*gd||gp*rd>=rp*gd)fail("gap order");if(gd>maxDen)maxDen=gd;
  let W=caps[j].map((x,h)=>(gd-gp)*x*l+gp*caps[k][h]*m),M=m*l*gd;
  if(sum(W)!==M)fail("capacity mass");
  // Independent direct deficit inequality at the rational gap point.
  for(const {n,t,q} of regs){let loss=sum(t.map((x,h)=>{let u=x*M-W[h]*n;return u>0n?u:0n}));if(K*loss<=q*n*M)fail("gap covered");checks++}
  gaps.push([j,k,gp.toString(),gd.toString()]);
  const refs=[[j,0],[j,1],[k,0],[k,1]];
  const left=refs.map(([i,z])=>fill(i,z,caps[j],m)).filter(x=>25n*x.E<=x.den*x.den);
  const right=refs.map(([i,z])=>fill(i,z,caps[k],l)).filter(x=>25n*x.E<=x.den*x.den);
  let witness=null;
  outer:for(const a of left)for(const b of right)if(covers(a,b)){witness=[j,k,a.i,a.z,b.i,b.z];break outer}
  if(witness)positive.push(witness);
  if(refs.some(([i,z])=>{let u=fill(i,z,W,M);return 25n*u.E<=u.den*u.den}))gapPositive++;
 }
 return {stalls:chain.stalls.length,regions:regs.length,strictGapChecks:checks,largestGapDenominator:maxDen.toString(),gapPositive,affineFullSegments:positive.length,gaps,positive};
}
console.log(JSON.stringify(audit(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')),JSON.parse(readFileSync(process.argv[4],'utf8'))),null,2));
