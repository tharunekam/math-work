function factorialBits(n){let a=1n;for(let z=2;z<=n;z++)a*=BigInt(z);return a.toString(2).length;}
function densityRow(R,H,ts){const M=1n<<BigInt(R), A=1n+3n*M, P=[R,R+1];
  const s=503, bonus=factorialBits(s)-1, minOrd=s*R+s*(s-1)/2+bonus, L=2*R+2, forced=2*R+1+(R+1)*L+R*(R+1)/2;
  const rows=ts.map(t=>{const d=t-1,c=factorialBits(t+2);return {t,d,c,level:Math.min(250000,minOrd-R-d*(R+1)-c),at:R+1,steps:0,
    large:forced>=t*H+c,near:minOrd-R-d*(3*R+3)-c};});
  for(const x of rows)if(x.large){x.level=Math.min(250000,x.near);x.at=3*R+3;}
  const alive=rows.filter(x=>!x.large);if(!alive.length)return rows;
  let cap=4*R+48,mask,coeff,E=2*R+1,previous=R+1,n=2;
  function push(e){const n=coeff.length,w=BigInt(e);if(n*(n+1)/2<cap)coeff.push(0n);
    for(let i=coeff.length-1;i>=1;i--)coeff[i]=(coeff[i]+(coeff[i-1]<<w))&mask;}
  function init(){mask=(1n<<BigInt(cap))-1n;coeff=[1n];for(const e of P)push(e);}
  init();
  while(alive.some(x=>E<x.t*H+x.c)&&previous<H){
    let z=coeff.at(-1);for(let i=coeff.length-2;i>=0;i--)z=(coeff[i]+BigInt(i+1)*z)&mask;
    const resid=(z-A)&mask;if(!resid){cap*=2;init();continue;}
    const e=(resid&-resid).toString(2).length-1;if(e<=previous)throw Error('inverse step');
    const k=Math.min(e,H);
    for(const x of alive){if(E>=x.t*H+x.c)continue;
      const missing=Math.max(503-n,0),endpoint=missing>=x.d?previous+1:k;
      const highExp=bonus+E+missing*endpoint+missing*(missing-1)/2;
      const val=Math.max(highExp,minOrd)-R-x.d*endpoint-x.c;x.steps++;
      if(val<x.level){x.level=val;x.at=endpoint;}}
    push(e);P.push(e);E+=e;previous=e;n++;
  }
  return rows;}
function runDensity(H,ts,a,b){const out=[];
 for(let R=a;R<=b;R++){const rs=densityRow(R,H,ts);out.push([R,rs.map(x=>[x.t,x.level,x.at,x.steps,+x.large])]);}
 return out;}
module.exports={densityRow,runDensity};
