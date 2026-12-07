// Node.js 18 or later. All polynomial and curve-identity evaluations use BigInt.
import assert from 'node:assert/strict';
const N = 210768n;
const fixtures = [
  {
    "r": 84,
    "seed": [
      12,
      -67,
      1
    ],
    "generator": [
      [
        "50949895317333009691142132",
        "910146038834407746361"
      ],
      [
        "130251667814387232272007111943560512638",
        "27457856116293477619419932575891"
      ]
    ],
    "root": 22
  },
  {
    "r": 102,
    "seed": [
      -534,
      1052,
      5
    ],
    "generator": [
      [
        "1982823023644449554163146450865641",
        "105424943903924632896664900"
      ],
      [
        "88292926917409555051480576743251708604205630343189",
        "1082468003321024836784034149910789107000"
      ]
    ],
    "root": 1
  },
  {
    "r": 1274,
    "seed": [
      1024,
      -2297,
      1
    ],
    "generator": [
      [
        "203745368079266957766083229321047234847868",
        "371675775154419348317039640121569"
      ],
      [
        "91966398968949315689592619227809993612906111783452574963640194",
        "7165498076805126518704512709056374121326373964497"
      ]
    ],
    "root": 10
  }
];
const v2 = n => { assert(n !== 0n); let k=0; while(n%2n===0n){k++;n/=2n;} return k; };
const mod = x => Number((x%16n+16n)%16n);
const inv = x => {for (let i=1;i<16;i+=2) if((x*i)%16===1)return i;throw Error('nonunit: '+x);};
const residue = (x,y) => {const g=Math.min(v2(x),v2(y));return mod(x/(2n**BigInt(g)))*inv(mod(y/(2n**BigInt(g))))%16;};
const ratOn = (G,a,b) => {const [[n,d],[s,t]]=G.map(v=>v.map(BigInt));return s*s*d**3n===t*t*(n**3n+a*n*d*d+b*d**3n);};
const answer=[];
for(const f of fixtures) {
  const r=BigInt(f.r),A=6n*r*r-2n,a=6n*A,b=-2n*A**3n-27n*N*N+4n;
  const [J,Z,D]=f.seed.map(BigInt);
  assert.equal(2n*J**3n+Z**3n+A*J*D*D-Z*D*D,N*D**3n);
  assert(ratOn(f.generator,a,b));assert(a%4n===0n && mod(b/4n)%2===1);
  const j0=BigInt(mod(J)*inv(mod(D))%16),z0=BigInt(mod(Z)*inv(mod(D))%16);
  const t0=BigInt(residue(-(6n*J*J+A*D*D),3n*Z*Z-D*D)),q=6n*j0+3n*z0*t0*t0,v=3n*z0*z0-1n;
  const h=6n*z0*t0,h2=3n*z0,c=h*h+2n*q*h2-12n*t0*t0*v,d=2n*q*h-4n*(t0**3n+2n)*v;
  let pairs=0;
  for(let j=1n;j<16n;j+=2n)for(let z=1n;z<16n;z+=2n) {
    if(mod(2n*j**3n+z**3n+A*j-z-N))continue;
    const t=(z-z0)*BigInt(inv(mod(j-j0))),u=t-t0,y=2n*(t**3n+2n)*(j-j0)+6n*j0+3n*z0*t*t;
    const U4=mod((2n*q*(y+q)+d*u)*BigInt(inv(mod(u*u)))+11n*c);
    assert.equal(U4,8);pairs++;
  }
  assert.equal(pairs,32);
  const [num,den]=f.generator[0].map(BigInt),x=BigInt(f.root);
  const H=den*((x*x-a)**2n-8n*b*x)-4n*num*(x**3n+a*x+b);
  const deriv=den*(4n*x*(x*x-a)-8n*b)-4n*num*(3n*x*x+a);
  assert(v2(H)>2*v2(deriv));
  answer.push({r:f.r,constants:[j0,z0,t0,q,c,d].map(mod),oddPairs:pairs,scaledAbscissae:[8],henselNumerator:f.root,v2H:v2(H),v2Derivative:v2(deriv)});
}
console.log(JSON.stringify(answer,null,2));
