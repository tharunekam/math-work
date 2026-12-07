import {verifyCovariants} from './covariants.mjs';

function reduction(input,steps,initialSquare){
  const F=input.map(BigInt);
  const eval4=(f,s,t)=>f.reduce((v,c,i)=>v+c*s**BigInt(4-i)*t**BigInt(i),0n);
  let [A,B,C,D]=[1n,0n,0n,1n], scale2=BigInt(initialSquare);
  for(const v of steps){
    if(v.rev)[A,B,C,D]=[B,A,D,C];
    const p=BigInt(v.p??1),h=BigInt(v.shift);
    [A,B,C,D]=[A*p,A*h+B,C*p,C*h+D];
    scale2*=p**BigInt(v.power??0);
  }
  const reduced=[2n,-216n,468n,-312n,-700n],target=verifyCovariants(8782,-54,reduced),original=verifyCovariants(8782,-54,F);
  const G=original.G.map(BigInt),g=target.G.map(BigInt);
  for(const x of [0n,1n,-1n,2n,-2n]){
    let s=A*x+B,t=C*x+D;
    if(eval4(F,s,t)!==scale2*eval4(reduced,x,1n))throw Error("quartic mismatch");
    if(eval4(G,s,t)*BigInt(target.B)!==scale2*BigInt(original.B)*eval4(g,x,1n))throw Error("abscissa mismatch");
  }
  if(A*D===B*C)throw Error("singular change");
  const sqrt=n=>{let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b}};
  const scale=sqrt(scale2);
  if(scale*scale!==scale2)throw Error("non-square scale");
  return{matrix:[A,B,C,D].map(String),determinant:String(A*D-B*C),scale:String(scale),form:reduced.map(String),G:target.G,B:target.B,operations:steps.length};
}

const original=["689318001756707129375199755139244012582282029170688","1753945001030684928543063484250145618240032622472499036160","1673568871043884159241842673823670882644563714006631500186910720","709722689133157257527937686714228205327109872936571536189108441317376","112866499891086354988616565181048577003419605956083756859608990366552424448"];
const steps=[
  {
    "rev": false,
    "shift": "-636116"
  },
  {
    "rev": true,
    "shift": "-17"
  },
  {
    "rev": true,
    "shift": "-8"
  },
  {
    "rev": true,
    "shift": "-46"
  },
  {
    "rev": false,
    "shift": "-1"
  },
  {
    "p": 2,
    "rev": false,
    "shift": "0",
    "power": 4
  },
  {
    "rev": false,
    "shift": "-1"
  },
  {
    "p": 2,
    "rev": false,
    "shift": "1",
    "power": 4
  },
  {
    "rev": false,
    "shift": "-2"
  },
  {
    "p": 2,
    "rev": false,
    "shift": "1",
    "power": 4
  },
  {
    "rev": false,
    "shift": "-1"
  },
  {
    "p": 3,
    "rev": false,
    "shift": "0",
    "power": 4
  },
  {
    "rev": false,
    "shift": "1"
  },
  {
    "p": 3,
    "rev": false,
    "shift": "2",
    "power": 4
  },
  {
    "p": 3,
    "rev": false,
    "shift": "2",
    "power": 4
  },
  {
    "rev": true,
    "shift": "-1"
  },
  {
    "p": 3,
    "rev": false,
    "shift": "0",
    "power": 4
  },
  {
    "p": 3,
    "rev": false,
    "shift": "0",
    "power": 4
  },
  {
    "p": 7,
    "rev": true,
    "shift": "0",
    "power": 4
  }
];
const initialSquare="4550224981318554641773953024";
console.log(JSON.stringify(reduction(original,steps,initialSquare),null,2));
