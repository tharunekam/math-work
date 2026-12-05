function check(ok,msg) {if(!ok)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
function rat(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d);return[n/g,d/g]}
function plus([n,d],[m,e]){return rat(n*e+m*d,d*e)}
function minus([n,d],[m,e]){return rat(n*e-m*d,d*e)}
function times([n,d],[m,e]){return rat(n*m,d*e)}
function over([n,d],[m,e]){return rat(n*e,d*m)}
function parseQ(s){const a=s.split('/').map(BigInt);return rat(...a)}
function sqrtFloor(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
function ceilPos(n,d){return (n+d-1n)/d}
function ellipticRatios(cert,precision) {
 const S=10n**BigInt(precision);
 const b=119191n,c=1183924204n,A=b*c;
 function enc([n,d]){check(n>=0n,'negative ball input');return [n*S/d,ceilPos(n*S,d)]}
 const add=([a,b],[c,d])=>[a+c,b+d];
 const mul=([a,b],[c,d])=>[a*c/S,ceilPos(b*d,S)];
 const div=([a,b],[c,d])=>[a*S/d,ceilPos(b*S,c)];
 const root=([a,b])=>[sqrtFloor(a*S),sqrtFloor(b*S)+1n];
 const one=[S,S];
 function rf(args){
  let v=args.map(enc);
  // Carlson 19.26.18 preserves the integral while reducing the spread by four.
  for(let i=0;i<110;i++){
   const [a,b,c]=v.map(root);
   const lambda=add(mul(a,b),add(mul(a,c),mul(b,c)));
   v=v.map(x=>{const [l,u]=add(x,lambda);return [l/4n,ceilPos(u,4n)]});
  }
  const upper=v.map(x=>x[1]).reduce((a,b)=>a>b?a:b);
  const center=[upper,upper];
  const q=v.map(([l,u])=>div([upper-u,upper-l],center));
  const delta=q.map(x=>x[1]).reduce((a,b)=>a>b?a:b);
  check(delta*2n<S,'Taylor ratio');
  const terms=Math.ceil(precision/55)+5;
  let coefficients=[one];
  for(const argument of q){
   let pow=one,beta=one;
   const seq=[];
   for(let n=0;n<=terms;n++){
    seq.push(mul(pow,beta));pow=mul(pow,argument);
    const u=BigInt(2*n+1),w=BigInt(2*n+2);
    beta=[beta[0]*u/w,ceilPos(beta[1]*u,w)];
   }
   const next=Array.from({length:terms+1},()=>[0n,0n]);
   for(let a=0;a<coefficients.length;a++)for(let b=0;a+b<=terms;b++){
    next[a+b]=add(next[a+b],mul(coefficients[a],seq[b]));
   }
   coefficients=next;
  }
  let total=[0n,0n];
  for(let n=0;n<=terms;n++){let w=BigInt(2*n+1),[l,u]=coefficients[n];total=add(total,[l/w,ceilPos(u,w)]);}
  let tail=S;for(let i=0;i<=terms;i++)tail=ceilPos(tail*delta,S);
  total[1]+=8n*BigInt(terms+3)**2n*tail;
  return div(total,root(center));
 }
 const periodRF=rf([rat(A-b),rat(0n),rat(c-b)]);
 const period=periodRF.map(x=>2n*x);
 const roots=[A,b,c].map(n=>rat(n)),b2=rat(A+b+c),b4=rat(A*b+b*c+c*A);
 const theta=cert.points.map(([sx,sy])=>{
  const x=parseQ(sx),y=parseQ(sy);
  const cubic=roots.map(h=>plus(x,h)).reduce(times);
  check(minus(times(y,y),cubic)[0]===0n,'source point');
  const slope=over(plus(plus(times(rat(3n),times(x,x)),times(rat(2n),times(b2,x))),b4),times(rat(2n),y));
  const x2=minus(minus(times(slope,slope),b2),times(rat(2n),x));
  return div(rf(roots.map(h=>plus(x2,h))),period);
 });
 check(period[0]*10n**12n>S,'period lower bound');
 return {precision,period,theta};
}
function dot(a,b){let n=0;for(let i=0;i<a.length;i++)n+=a[i]*b[i];return n;}
function max2(n){return (n<0n?-n:n).toString(2).length;}
function gsFloat(rows){
 const m=rows.length;
 const bits=Math.max(...rows.flat().map(max2));
 const fl=x=>{const n=x<0n?-x:x;if(n===0n)return 0;const shift=Math.max(0,max2(n)-50);
  return (x<0n?-1:1)*Number(n>>BigInt(shift))*Math.pow(2,shift-bits);};
 const g=[],mu=[],length=[];
 for(let i=0;i<m;i++){
  const v=rows[i].map(fl),coeff=Array(m).fill(0);
  for(let repeat=0;repeat<2;repeat++)for(let j=0;j<i;j++){
   const c=dot(v,g[j])/length[j];coeff[j]+=c;
   for(let k=0;k<m;k++)v[k]-=c*g[j][k];
  }
  const n=dot(v,v);if(!(n>0))throw Error('float GSO rank');
  mu.push(coeff);g.push(v);length.push(n);
 }
 return {mu,length};
}
function latticeLower(rf,scaleDigits,heightDigits){
 const dim=rf.theta.length+1;
 const identity=()=>Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>i===j?1n:0n));
 let U=identity(),rows,rounds=0;
 const S=10n**BigInt(rf.precision);
 const theta=rf.theta.map(row=>row.map(BigInt));
 const build=(U,w,c)=>U.map(u=>[...u.slice(0,dim-1),u.slice(0,dim-1).reduce((sum,e,j)=>sum+e*w[j],u[dim-1]*c)]);
 let weights;
 for(let digs=3;;digs=Math.min(digs+3,scaleDigits)){
  const C=10n**BigInt(digs);
  weights=theta.map(([l,u])=>{const floor=l*C/S;check(floor===u*C/S,'floor interval crosses an integer');return floor;});
  rows=build(U,weights,C);
  let k=1;
  while(k<dim){
   rounds++;let g=gsFloat(rows);
   for(let j=k-1;j>=0;j--){const v=Math.round(g.mu[k][j]);
    if(!v)continue;
    check(Number.isSafeInteger(v),'unstable floating reduction');
    for(const m of [U,rows])for(let h=0;h<dim;h++)m[k][h]-=BigInt(v)*m[j][h];
    g=gsFloat(rows);
   }
   if(g.length[k]>=(0.75-g.mu[k][k-1]**2)*g.length[k-1])k++;
   else{for(const m of [U,rows])[m[k-1],m[k]]=[m[k],m[k-1]];k=Math.max(k-1,1);}
  }
  if(digs===scaleDigits)break;
 }
 const dp=(a,b)=>a.reduce((v,e,j)=>v+e*b[j],0n);
 const det=(m)=>{
  if(!m.length)return 1n;
  m=m.map(r=>r.slice());let prev=1n,sign=1n;
  for(let i=0;i<m.length-1;i++){
   let k=i;while(k<m.length&&m[k][i]===0n)k++;if(k===m.length)return 0n;
   if(k!==i){[m[k],m[i]]=[m[i],m[k]];sign=-sign;}
   const pivot=m[i][i];
   for(let h=i+1;h<m.length;h++)for(let j=i+1;j<m.length;j++)m[h][j]=(m[h][j]*pivot-m[h][i]*m[i][j])/prev;
   prev=pivot;
  }
  return sign*m[m.length-1][m.length-1];
 };
 check(abs(det(U))===1n,'basis transform determinant');
 const gram=rows.map(x=>rows.map(y=>dp(x,y)));
 const grams=[1n];for(let i=1;i<=dim;i++)grams.push(det(gram.slice(0,i).map(r=>r.slice(0,i))));
 const H=10n**BigInt(heightDigits);
 // A hypothetical |sum m_i theta_i+k| < H/C creates a nonzero vector
 // of squared length < (dim-1)*H^2 + (dim*H)^2.
 const threshold=BigInt(dim-1+dim*dim)*H*H;
 for(let i=1;i<=dim;i++)check(grams[i]>threshold*grams[i-1],'Gram certificate below goal '+i);
 return {scaleDigits,heightDigits,rounds,weights:weights.map(String),matrix:U.map(row=>row.map(String)),
      shortestLowerLog10:Math.min(...grams.slice(1).map((g,i)=>(g.toString().length-grams[i].toString().length-1)/2))};
}
import { readFileSync } from 'node:fs';
const data = JSON.parse(readFileSync(new URL('./rank-five-certificate.json', import.meta.url), 'utf8'));
const ratios = ellipticRatios(data, 1700);
const runs = [[865,140],[345,55]].map(([s,h]) => latticeLower(ratios,s,h));
process.stdout.write(JSON.stringify({parameter: 9932, rank: 5, runs}, null, 2)+'\n');
