'use strict';
function result(){
 let masks=0,missingSites=0,weightedChecks=0,branches=0;
 for(let w=1;w<=17;w++){for(let A=1<<(w-1);A<(1<<w);A++){
  const P=3*A,lost=A&~P;if(lost&(lost<<1))throw Error('adjacent missing');
  let m=0;for(let j=0;j<=w;j++){if(!((A>>j)&1)){if(m>1)throw Error('two losses in run');m=0;}else if((lost>>j)&1){m++;missingSites++;}}
  for(let R of [8*w+8,103*w+37]){let x=0;for(let j=0;j<w+2;j++)x+=(((A>>j)&1)-((P>>j)&1))*(R+j);
   let a=Math.ceil(w/2);if(x>a*(R+w-a))throw Error('net area');weightedChecks++;}masks++;}}
 for(let R=16;R<=3000;R++){let w=Math.floor((R-8)/8),a=Math.ceil(w/2);
  const early=a*(R+w-a)+9*R*w+3*w*(w-1)/2;
  if(early*256>=311*R*R)throw Error('early debit');
  let N=4*w*6400+193*R*5+20*R+2*6400;
  if(3*N>2*R*6400)throw Error('N bound');
  for(let [k,c] of [[2,1],[3,3],[4,1]]){let s=k*w+c,t=R-s,area=t*(2*k*R+s+R-1)/2;
   if(k===2){if(32*area<=63*R*R||t<3*R/4+1)throw Error('quadratic');}
   else if(area*192<=413*R*R)throw Error('cubic/quartic');
   branches++;}}
 return{binaryMasks:masks,missingSites,weightedChecks,endpointChecks:branches,oldFraction:'1/8',newFraction:'193/256',additionalArea:'R log₂(R)/16',factor:'193/32'};
}
function smallWidths(){
 let D=[],H=[];
 const E=new Map();
 function elem(a){if(!E.has(a)){let A=[1,0,0,0,0];let i=1,z=a;while(z){if(z%2)for(let k=4;k>0;k--)A[k]+=A[k-1]*i;i*=2;z=Math.floor(z/2);}if(A.some(v=>!Number.isSafeInteger(v)))throw Error('entry range');E.set(a,A);}return E.get(a);}
 for(let w=1;w<=8;w++){let L=2**w,s={w,a:0,quadratic:0,cubic:0,quartic:0,notNegative:0,maxNeg:[0,0,0],largest:[0,0,0]};
 for(let A=L/2;A<L;A++)if(A%2){s.a++;let P=3*A,x=elem(A),p=elem(P);for(let B=0;B<L;B++){let d=12*x[2]+3*B-2*p[2];if(d<0){s.quadratic++;s.maxNeg[0]=Math.max(s.maxNeg[0],-d);continue;}s.largest[0]=Math.max(s.largest[0],d);let sq=0,wt=1,zz=d;while(zz){if(zz%2)sq+=wt*wt;wt*=2;zz=Math.floor(zz/2);}let ed=[1,d,(d*d-sq)/2],eb=elem(B);for(let C=0;C<L;C++){let e=60*x[3]+12*A*B+3*C-6*p[3]-6*A*d;if(e<0){s.cubic++;s.maxNeg[1]=Math.max(s.maxNeg[1],-e);continue;}s.largest[1]=Math.max(s.largest[1],e);let f=360*x[4]+60*x[2]*B+12*eb[2]+12*A*C-24*p[4]-6*p[2]*d-2*ed[2]-6*A*e;if(!Number.isSafeInteger(f))throw Error('f range');if(f+3*(L-1)>=0){s.notNegative++;if(D.length<3)D.push([w,A,B,C,f]);}else s.quartic++;s.maxNeg[2]=Math.max(s.maxNeg[2],-f);}}}
 H.push(s);}
 return{rows:H,exceptions:D};
}
function independentWidths(){
 const pow=(a,n)=>a**BigInt(n),memo=new Map();
 function sym(a){if(!memo.has(a)){let b=BigInt(a),p=[0n,0n,0n,0n,0n],w=1n;
    while(b){if(b&1n)for(let i=1;i<=4;i++)p[i]+=pow(w,i);w*=2n;b/=2n;}
    let e=[1n];for(let i=1;i<=4;i++){let z=0n;for(let j=1;j<=i;j++)z+=(j%2?1n:-1n)*e[i-j]*p[j];if(z%BigInt(i))throw Error('Newton');e[i]=z/BigInt(i);}memo.set(a,e);}return memo.get(a);}
 const checked=[];let families=0n,rows=0;
 for(let w=1;w<=8;w++){let L=2**w,V=BigInt(L-1),out=[0n,0n,0n];for(let A=L/2;A<L;A++)if(A%2){families+=BigInt(L)**3n;let a=BigInt(A),E=sym(A),P=sym(3*A);for(let B=0;B<L;B++){
    rows++;let b=BigInt(B),d=12n*E[2]+3n*b-2n*P[2];if(d<0n){out[0]=out[0]>-d?out[0]:-d;continue;}
    let e0=60n*E[3]+12n*a*b-6n*P[3]-6n*a*d;
    if(e0<0n)out[1]=out[1]>-e0?out[1]:-e0;
    let c=e0>=0n?0n:(2n-e0)/3n;if(c>V)continue;
    let sd=sym(Number(d)),eb=sym(B);
    function quart(C,D){return 360n*E[4]+60n*E[2]*b+12n*eb[2]+12n*a*C+3n*D-24n*P[4]-6n*P[2]*d-2n*sd[2]-6n*a*(e0+3n*C);}
    if(quart(c,V)>=0n||e0+3n*c<0n)throw Error('quartic sign');
    let low=quart(V,0n);if(low<0n)out[2]=out[2]>-low?out[2]:-low;
 }}for(let j=0;j<3;j++)if(out[j]>=1n<<BigInt((j+2)*w+[1,3,1][j]))throw Error('digit magnitude');
 checked.push([w,...out.map(Number)]);}
 return{integerPairs:rows,fourMaskConfigurations:families.toString(),widthAndThreeMaxNegativeMagnitudes:checked};
}
function all(){
 const a=result(),b=smallWidths(),c=independentWidths();if(b.exceptions.length||b.rows.some((z,i)=>z.notNegative||z.maxNeg.join(',')!==c.widthAndThreeMaxNegativeMagnitudes[i].slice(1).join(',')))throw Error('independent small signs');
 return{areaCheck:a,smallWidthCounts:b.rows,independentBigIntegerEndpointCheck:c};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(all(),null,2));
