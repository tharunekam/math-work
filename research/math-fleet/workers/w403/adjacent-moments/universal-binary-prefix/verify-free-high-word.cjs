'use strict';
const {rawBase,fitWords,certPhaseCells,areaRange}=require('./verify-wide-interval-edits.cjs');

function floorPatternWord(p,i){return p.ds[p.u+((i-p.u)%p.v+p.v)%p.v];}
function blockDP(ps,h,L=240,which=-1){
 const B=8;let st=new Map();const id=(a,b,c)=>(a*16+b)*32+c+16;
 for(let a=0;a<=3;a++)for(let b=0;b<=6;b++)for(let c=-12;c<=7;c++)st.set(id(a,b,c),0);
 for(let i=0;i<L;i++){
  const k0=floorPatternWord(ps[2],i),k1=floorPatternWord(ps[3],i),k2=floorPatternWord(ps[4],i),next=new Map();
  for(let [key,w] of st){const Q=key>>5,a=Q>>4,b=Q&15,c=(key&31)-16;
   for(let x=0;x<2;x++){if(which>=0&&which!==x)continue;const u=k0+a+3*x,v=k1+b+6*x,t=k2+c-12*x,n=id(u>>1,v>>1,t>>1),
    val=w+(3*B+h)*(u&1)+(4*B+h)*(v&1)+(5*B+h)*(t&1)-(3*B+h+1)*x;
    if(!next.has(n)||next.get(n)>val)next.set(n,val);}
  }st=next;
 }return Math.min(...st.values());
}

function freeWordProof(phases){
 const L=480,gap=Array(8).fill(Infinity),gapCap=Array(8).fill(0),full=[Infinity,Infinity],bounds=[Infinity,Infinity,Infinity],settle=[0,0,0],rows=[];
 let fullSelectedMax=0,minCost=Infinity;
 for(let r=0;r<60;r++){
  const p=phases[r],s=75+(r-75+120)%60,area=[];
  for(let u=0;u<3;u++){const R=s+60*u;let A=0;
   for(let k=1;k<3;k++){const pt=p[k-1];for(let i=0;i<R;i++)if(pt.ds[i<pt.u?i:pt.u+(i-pt.u)%pt.v])A+=k*R+i;}
   area.push(4*(A-(4*R*R-R))+5*R*R+40*R);}
  [area[0],area[1]-area[0],area[2]-2*area[1]+area[0]].forEach((x,j)=>bounds[j]=Math.min(bounds[j],x));
  for(let k=0;k<3;k++){const pt=p[k+2];let v=0;for(let i=0;i<16;i++)if(pt.ds[i<pt.u?i:pt.u+(i-pt.u)%pt.v])v+=2**i;
   const y=v+[3,0,-24][k];if(y<0||y>=65536||pt.u>480||60%pt.v)throw Error('unsettled stream');
   settle[k]=Math.max(settle[k],(v^y)===0?0:32-Math.clz32(v^y));}
  const f=Array.from({length:8},(_,h)=>blockDP(p,h,L)),z=Array.from({length:8},(_,h)=>blockDP(p,h,L,0)),sum=f.reduce((x,y)=>x+y,0);
  minCost=Math.min(minCost,...f,...z);rows.push({r,free:f,zero:z});
  for(let h=0;h<8;h++){const total=sum-f[h]+z[h];gap[h]=Math.min(gap[h],total-38400);gapCap[h]=Math.max(gapCap[h],total);}
  if(r%12===1||r%12===11){const t=r%12===1?0:1;full[t]=Math.min(full[t],sum-38400);fullSelectedMax=Math.max(fullSelectedMax,sum);}
 }
 if(Math.min(...gap)<=0||Math.min(...full)<=0||Math.min(...bounds)<0||minCost<=0)throw Error('incomplete proof');
 return {RLower:2**24,period:60,blockLength:L,bins:8,carryStateBox:[[0,3],[0,6],[-12,7]],verifiedTransitionChecks:
     '(bitwise arithmetic rechecked independently against floor/mod below)',sumDenominator:30720,baselineAreaCoefficients:bounds,fixedBoundaryAffectedBitLengths:settle,
   gapExcessNumerators:gap,largestGapKSum:Math.max(...gapCap),freeExcessNumeratorsByRmod12:{1:full[0],11:full[1]},largestSelectedFreeSum:fullSelectedMax,
   minimumLocalCost:minCost,rows};
}
function verifyWiring(){
 let carryChecks=0,wholeMasks=0;
 for(let b=0;b<=1;b++)for(let x=0;x<=1;x++)for(const [m,a,z] of [[3,0,3],[6,0,6],[-12,-12,7]])for(let c=a;c<=z;c++){const y=b+c+m*x;
   if((y>>1)!==Math.floor(y/2)||(y&1)!==((y%2+2)%2))throw Error('carry convention');carryChecks++;}
 for(let R=2;R<=12;R++){
  const M=1n<<BigInt(R),C=3n+6n*M-12n*M*M,mask=M**3n-1n,b=rawBase(R);let Y=0n;for(let i=3*R;i<6*R;i++)if(b[i])Y+=1n<<BigInt(i-3*R);
  const B=(Y+3n-24n*M*M)&mask;if(B!==((Y-C*(2n*M-1n))&mask))throw Error('baseline sign');
  for(let x=0n;x<M;x++){let carry=0,out=0n;for(let k=0;k<3;k++){const m=[3,6,-12][k];for(let i=0;i<R;i++){
    const e=k*R+i,s=Number((B>>BigInt(e))&1n)+m*Number((x>>BigInt(i))&1n)+carry,bit=((s%2)+2)%2;
    out+=BigInt(bit)<<BigInt(e);carry=(s-bit)/2;}}
   if(out!==((B+C*x)&mask))throw Error('joined carries');wholeMasks++;}
 }
 return {singleStepSignCases:carryChecks,completeSmallMaskWiring:wholeMasks};
}

const ps=fitWords();certPhaseCells(ps);
console.log(JSON.stringify({proof:freeWordProof(ps),wiring:verifyWiring()},null,2));
