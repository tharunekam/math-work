function fullRow(P,d){const n=P.length,a=Array.from({length:n+1},()=>1n);
  for(let i=0;i<n;i++){const w=1n<<BigInt(P[i]);for(let j=0;j<n-i;j++)a[j]+=BigInt(d+j)*w*a[j+1];}
  return a[0];}
function valuation(n){const x=n<0n?-n:n;return (x&-x).toString(2).length-1;}
function directFrom(P,Y){const S=P.slice();let v=fullRow(S,1);
  while(v<Y){const e=valuation(Y-v);if(S.length&&e<=S.at(-1))return false;
    v+=(1n<<BigInt(e))*fullRow(S,2);S.push(e);}
  return v===Y;}
function replay(R,B,upper){const m=1n<<BigInt(R),A=upper?1n+3n*m:1n+9n*m+24n*m*m;
  const C=upper?9n+36n*m:3n+36n*m+120n*m*m,D=upper?24n+120n*m:0n;
  const degree=upper?2:1,bits=(A+C+D).toString(2).length;
  const P=upper?[R,R+1]:[R,R+3,2*R+3],hits=[];
  let at=P.at(-1)+1,E=P.reduce((a,b)=>a+b),cap=64,mask,jets,depth,steps=0,checked=0,raw=0,maxE=0;
  function take(e){const w=BigInt(e);for(let j=0;j<depth-1;j++)jets[j]=(jets[j]+((BigInt(j+1)*jets[j+1])<<w))&mask;}
  function setup(){mask=(1n<<BigInt(cap))-1n;depth=1;while(depth*(depth+1)/2<cap)depth++;jets=Array(depth).fill(1n);for(const e of P)take(e);}
  setup();
  if(!upper){for(let k=R+2;k<at&&k<=B;k++){
    raw++;if(directFrom([],A+(C<<BigInt(k))))hits.push(k);}}
  while(at<=B&&E<degree*B+bits){
    const mval=(jets[0]-A)&mask;if(!mval){cap*=2;setup();continue;}
    const e=valuation(mval);if(e<at)throw Error('non-increasing');steps++;maxE=Math.max(maxE,e);
    const end=Math.min(e,B),start=Math.max(at,Math.floor((E-bits)/degree)+1);
    if(start<=end){const v=fullRow(P,1),w=fullRow(P,2);
      for(let k=start;k<=end;k++){const x=1n<<BigInt(k),y=A+(C+D*x)*x;checked++;
        if(y===v){hits.push(k);continue;}if(y<v)continue;
        const j=valuation(y-v);if(j<k||v+(w<<BigInt(j))>y)continue;
        if(directFrom(P,y))hits.push(k);}}
    if(e>=B)break;take(e);P.push(e);at=e+1;E+=e;
  }
  return [R,steps,maxE,checked,raw,hits];}
module.exports={replay};
