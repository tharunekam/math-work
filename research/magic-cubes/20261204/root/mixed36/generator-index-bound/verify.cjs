function bitSqrt(n){
 if(n<0n)throw Error('negative integer');
 let rem=n,res=0n,c=1n;while((c<<2n)<=n)c<<=2n;
 while(c>0n){if(rem>=res+c){rem-=res+c;res=(res>>1n)+c;}else res>>=1n;c>>=2n;}
 return res;
}

function gcdH(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function fracH(a,b=1n){const g=gcdH(a,b)*(b<0n?-1n:1n);return [a/g,b/g];}
function subH(x,y){return fracH(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);}
function mulH(x,y){return fracH(x[0]*y[0],x[1]*y[1]);}
function divH(x,y){return fracH(x[0]*y[1],x[1]*y[0]);}
function hPoints(){const k=4222483867n,N=216n*k,B=-432n*k*k;
 const vals=[342n,5208n,618n,11742n,12696n,15000n].map(M=>{
  const w=bitSqrt(3n*M*(4n*N-M**3n)),x=fracH(12n*N,36n*M),y=fracH(12n*N*w,216n*M*M);
  if(subH(mulH(y,y),mulH(x,mulH(x,x))).join(',')!==[B,1n].join(','))throw Error('scaling');
  return [x,y];
 });
 return {B,vals};
}
function doubleX(x,B){const [a,b]=x,C=B*b**3n;
 let v=a*(a**3n-8n*C),w=4n*b*(a**3n+C);
 // For coprime (a,b), a common prime of v,w must divide 6B.
 for(const p of [2n,3n,7n,19n,31n,61n,103n,163n])while(v%p===0n&&w%p===0n){v/=p;w/=p;}
 return [v,w];
}
function heightBits(x,B,m){for(let i=0;i<m;i++)x=doubleX(x,B);
 const X=x[0]>=x[1]?x[0]:x[1];return X.toString(2).length;
}
function allHB(m){const {B,vals}=hPoints(),bits=[];
 for(let i=0;i<6;i++){const row=[];for(let j=0;j<=i;j++){let x=vals[i][0];if(i!==j){
  const slope=divH(subH(vals[i][1],vals[j][1]),subH(vals[i][0],vals[j][0]));
  x=subH(subH(mulH(slope,slope),vals[i][0]),vals[j][0]);}
  row.push(heightBits(x,B,m));}bits.push(row);}
 return bits;
}
function addH(a,b){return fracH(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
function timesH(a,z){return mulH(a,[BigInt(z),1n]);}
function cmpH(a,b){const z=a[0]*b[1]-b[0]*a[1];return z<0n?-1:z>0n?1:0;}
function log12H(num,den){
 if(num<den||num>2n*den)throw Error('log outside [1,2]');
 const t=fracH(num-den,num+den),v=mulH(t,t);let pow=t,sum=[0n,1n];
 for(let i=0;i<12;i++){sum=addH(sum,divH(timesH(pow,2),[BigInt(2*i+1),1n]));pow=mulH(pow,v);}
 const tail=divH(timesH(pow,2),timesH(subH([1n,1n],v),25));
 return [sum,addH(sum,tail)];
}
function constants(){
 const {B}=hPoints(),A=-B,lg2=log12H(2n,1n),lg32=log12H(3n,2n),lg3=[addH(lg2[0],lg32[0]),addH(lg2[1],lg32[1])];
 const e=BigInt(A.toString(2).length-1),lga=log12H(A,1n<<e),lgA=[addH(timesH(lg2[0],e),lga[0]),addH(timesH(lg2[1],e),lga[1])];
 const div=(q,z)=>divH(q,[BigInt(z),1n]);
 const min=subH(subH(subH(div(lgA[0],18),div(timesH(lg2[1],2),9)),div(lg3[1],4)),[4n,1000n]);
 const minTarget=fracH(2367n,1000n),upper=addH(addH(div(lgA[1],6),div(lg2[1],3)),div(lg3[1],4));
 const lower=addH(div(lg3[1],4),[5n,1000n]);
 if(cmpH(lg2[0],[69314718n,100000000n])<=0||cmpH(lg2[1],[69314719n,100000000n])>=0||
    cmpH(min,minTarget)<=0||cmpH(upper,[9n,1n])>=0||cmpH(lower,[28n,100n])>=0)throw Error('invalid rational estimates');
 const k=4222483867n,tam=[];
 for(const p0 of [7,19,31,61,103,163]){const p=BigInt(p0),q=B/(p*p),c=(q%p+p)%p;
   if(B%(p*p)||q%p===0n)throw Error('bad prime multiplicity');
   let a=0n;while(a<p&&a*a%p!==c)a++;if(a===p)throw Error('missing unit square');
   tam.push({p:p0,valuation:2,unit_mod_p:Number(c),square_root_mod_p:Number(a),tamagawa_index:3});}
 return {B:String(B),v2:4,v3:3,other_bad_primes:tam,canonical_height_lower_bound_strict:'2367/1000',height_difference_bounds:['-28/100','9']};
}

function heightIntervals(bits,m){
 const U=100000000n,D=4n*U*4n**BigInt(m);
 const hs=bits.map(row=>row.map(z=>[(BigInt(z)-1n)*69314718n-18n*U,BigInt(z)*69314719n+56000000n]));
 const range=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>{
  if(i===j)return hs[i][i].map(x=>2n*x);
  const h=hs[Math.max(i,j)][Math.min(i,j)],a=hs[i][i],b=hs[j][j];
  return [h[0]-a[1]-b[1],h[1]-a[0]-b[0]];}));
 function prod(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]].sort((a,b)=>a<b?-1:a>b?1:0);return [v[0],v[3]];}
 const det=[0n,0n];
 function rec(i,mask,sign,interval){if(i===6){if(sign){det[0]-=interval[1];det[1]-=interval[0];}else{det[0]+=interval[0];det[1]+=interval[1];}return;}
  for(let j=0;j<6;j++)if(!(mask>>j&1)){let inv=0;for(let l=j+1;l<6;l++)inv^=mask>>l&1;
   rec(i+1,mask|(1<<j),sign^inv,prod(interval,range[i][j]));}}
 rec(0,0,0,[1n,1n]);
 const den=D**6n,ub=det[1]*64n*1000n**6n,lb=3n*den*2367n**6n;let I=0n;while((I+1n)**2n*lb<ub)I++;
 return {scale:String(D),gram_intervals:range.map(row=>row.map(v=>v.map(String))),regulator_numerators:det.map(String),
  regulator_denominator:String(den),display:det.map(a=>Number(a)/Number(den)),index_upper:Number(I)};
}

function main(){
 const m=8,bits=allHB(m),r=heightIntervals(bits,m),c=constants();
 const lower=BigInt(r.regulator_numerators[0]),upper=BigInt(r.regulator_numerators[1]),den=BigInt(r.regulator_denominator);
 if(lower*1000n<=302405n*den||upper*1000n>=304307n*den||r.index_upper!==6)throw Error('bound not established');
 return {constants:c,doublings:m,terminal_height_bit_lengths:bits,...r,possible_odd_indices:[1,3,5]};
}

console.log(JSON.stringify(main(),null,2));
