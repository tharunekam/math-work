const A=512n,B=511n,J=65536n,M=3072,E=12300n,D=96n;
const breaks=[[0,30],[2,29],[4,28],[6,27],[8,26],[10,25],[12,24],[15,23],[17,22],[20,21],[22,20],[25,19],[28,18],[31,17],[34,16],[37,15],[41,14],[44,13],[48,12],[53,11],[57,10],[62,9],[68,8],[74,7],[81,6],[89,5],[99,4],[112,3],[130,2],[160,1]];
const coefficients=[[0,96,96],[27,86,105],[74,78,111],[104,72,115],[131,67,118],[178,55,124],[235,45,128],[281,39,130],[355,27,133],[459,21,134],[498,14,135]];
const powA=e=>1n<<(9n*e);
let Z=0n;
for(let d=0;d<=M;d++){
  const D=BigInt(d),S=BigInt(breaks.findLast(([start])=>start<=d)[1]);
  const x=4n*D+6n*S,y=2n*D+6n*S;
  if(B**(12n*S)*(powA(12n*D)+B**(12n*D))>powA(12n*(S+D))||x>E||y>E||D+S>=J)throw Error('bad shift at '+d);
  const [,xx,yy]=coefficients.findLast(([start])=>start<=d),X=BigInt(xx),Y=BigInt(yy);
  if(X*X+Y*Y>2n*96n**2n)throw Error("pair budget failed at "+d);
  Z+=(d===0?1n:2n)*(J-D-S)*(X*B**x*powA(E-x)+Y*B**y*powA(E-y));
}
const low=(A**4n-B**4n)**4n*Z**2n;
const high=D**2n*powA(2n*E)*(8n*J*(A**4n-B**4n)+16n*A**4n)*(J*(A**12n-B**12n)+2n*A**12n);
if(!(3n*high<2n*low)||A**3n>B**4n)throw Error('invalid separation');
const calibration={base:[512,511],bins:Number(J),maximum_offset:M,offsets_checked:M+1,
denominator_exponent:Number(E),margin_ppm:Number(1000000n*(2n*low-3n*high)/(3n*high)),
lower_bits:low.toString(2).length,upper_bits:high.toString(2).length};

const K0=powA(4n*J),H=B**(12n*J),maxFourth=powA(4n*J);
const Q=J*(A**4n-B**4n)*powA(4n*(J-1n))*B**(4n*J);
const testCost=J*(A**12n-B**12n)*powA(12n*(J-1n))*H+2n*powA(12n*J)*H;
const signal=(A**4n-B**4n)**2n*powA(8n*J-8n-E)*B**(8n*J)*Z;
const L=2n*(H*signal)**2n;
const U=3n*D**2n*(8n*H**2n*Q+16n*H*K0**3n*maxFourth)*testCost;
if(L<=U)throw Error("direct inequality failed");
calibration.endpoint_scale=Number(D);
calibration.coefficient_steps=coefficients.length;
calibration.price=[3,2];
calibration.direct_bits=[L.toString(2).length,U.toString(2).length];
calibration.direct_margin_ppm=Number(1000000n*(L-U)/U);
export {A,B,J,D,K0,H,Q,maxFourth,testCost,signal,calibration};

