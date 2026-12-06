"use strict";
// Exact integer comparisons for the finite Gaussian and Sinkhorn estimates.
function rational(a,b=1n){return [BigInt(a),BigInt(b)];}
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const pow=([a,b],n)=>[a**BigInt(n),b**BigInt(n)];
const checks=[];
function less(name,[a,b],[c,d]){if(!(b>0n&&d>0n&&a*d<c*b))throw Error(name);checks.push(name);}
function expLower(x,n){let term=rational(1),sum=term;for(let k=1;k<=n;k++){term=mul(mul(term,x),rational(1,k));sum=add(sum,term);}return sum;}
function expUpper(x,n){let t=rational(1);for(let k=1;k<=n+1;k++)t=mul(mul(t,x),rational(1,k));const [a,b]=x;if(a>=b*BigInt(n+2))throw Error("geometric tail ratio");return add(expLower(x,n),mul(t,[b*BigInt(n+2),b*BigInt(n+2)-a]));}
less("e < 87/32",expUpper(rational(1),12),rational(87,32));
less("log(11/4) > 1+1/256",mul(rational(87,32),rational(256,255)),rational(11,4));
less("natural quadratic coefficient",add(rational(2,4096),mul(pow(rational(1024,1023),2),rational(19,20))),rational(191,200));
less("natural quadratic tilt below 7/2",pow(rational(4000,371),10),pow(rational(7,2),19));
less("natural bad-event normalizer",pow(rational(20),20),pow(rational(24),19));
less("large displacement capacity threshold",rational(18,5),expLower(rational(330,256),14));
less("perturbation trace below 58",mul(rational(30),pow(rational(104,10),2)),pow(rational(5699,100),2));
const l=rational(39,40),eps=rational(1,2048),c2=rational(1024,1023);
less("maximum positive tilt exponent",add(mul(mul(rational(2),eps),l),mul(pow(c2,2),pow(l,2))),rational(96,100));
less("sum of positive tilt exponents",add(mul(rational(116),eps),mul(pow(c2,2),rational(101,100))),rational(107,100));
less("log(25)/.96 below 3.36",rational(25),expLower(rational(336*96,10000),22));
less("centered tilt determinant below 7",expUpper(rational(336*107,20000),18),rational(7));
less("tilted variances inflate by less than 43",mul(l,add(c2,eps)),rational(42,43));
less("three omitted coordinates cost less than 1.01",expUpper(add(mul(rational(6*1001,1000),eps),mul(rational(3*1002,1000),pow(eps,2))),4),rational(101,100));
less("58+4.04 tilted normalizer below 2^90",expUpper(rational(6204,100),240),rational(2n**90n));
const n=2n**160n, root=2n**80n;
less("overlap exceeds 1/16",add(add(rational(1,16),rational(42,10000)),rational(9,32n*n*n)),rational(9,128));
less("band coefficient below 2^11",mul(rational(2*134),pow(rational(27,10),2)),rational(2048));
less("relative error at large tau",mul(rational(2n**22n),add(rational(101,100n*2n**29n),rational(104,10n*root))),rational(1,64));
less("pair overlap exceeds 1/258",add(rational(1,258),rational(8,n)),rational(1,256));
less("small displacement primitive error",rational(2n**72n,root),rational(1,64));
const cutoff90=2n**90n,root90=2n**45n,K=1224n;
less("log scale drift below ten to minus four",mul(rational(30),pow(rational(2n**29n*10000n,root90),2)),rational(1));
less("medium displacement band prefactor",mul(rational(268n*K),pow(rational(27,10),2)),rational(2500000));
less("medium derivative error below capacity margin",mul(rational(2500000),add(rational(101,100n*2n**26n),rational(104,10n*root90))),rational(11,256));
less("diagonal projector bound",add(rational(1n+2n**19n),rational(2n**39n,root90)),rational(2n**20n));
less("single minor at the smaller cutoff",rational((6n*2n**20n+2112n)*K),rational(2n**33n));
less("pair minor at the smaller cutoff",add(mul(rational(1033,2),rational(32n+8n*K*2n**20n)),rational(4n*K*2n**20n)),rational(2n**43n));
less("scale difference at the smaller cutoff",mul(pow(rational(27,10),3),rational(1n+4n*2n**26n)),rational(2n**33n));
less("small primitive error at the smaller cutoff",add(rational(2n**35n,root90),rational(2n**82n+2n**36n,cutoff90)),rational(1,64));
const cutoff45=2n**45n;
less("scale continuation at 2^45",rational(495n**2n*30n*1000n**2n),rational(cutoff45));
less("row drift budget",add(add(expUpper(rational(2,1000),12),rational(-1)),rational(2n*729n*548n,10000n*2n**22n)),rational(21,10000));
less("terminal cofactor ratio squared",mul(rational(2),pow(rational(800,49),2)),rational(534));
less("pair deletion ratio upper",mul(pow(rational(cutoff45+2755n,cutoff45),2),rational(cutoff45,cutoff45-8n)),rational(cutoff45+5520n,cutoff45));
less("per-band bound prefactor",mul(rational(2*2602),pow(rational(27,10),2)),rational(38000));
less("medium error with elementary minors",rational(38000,1000000),rational(11,256));
const upperZ=rational(548,100), invSqrt=rational(1,2n**22n);
less("Toeplitz scale difference coefficient",add(mul(pow(rational(27,10),2),add(rational(27,10),mul(rational(54,10),upperZ))),mul(rational(236*1458,100),mul(upperZ,invSqrt))),rational(236));
less("residual H coefficient",mul(pow(rational(27,10),2),rational(5520*73,10)),rational(294000));
less("residual constant term",add(rational(27*236*2610,10),mul(pow(rational(27,10),2),rational(5520*638))),rational(27500000));
less("natural band gradient difference",add(rational(108),mul(rational(472),pow(rational(27,10),3))),rational(9410));
less("full small-displacement error at 2^45",rational(19100n+9410n+27500000n+294000n*4000001n,cutoff45),rational(11,256));
const result={cutoff:"2^45",checks,passed:checks.length,scope:"Selected exact constant comparisons in the paper proof; the original theorem has no kernel verdict here."};
if(typeof module!=="undefined"){module.exports=result;if(require.main===module)console.log(JSON.stringify(result,null,2));}
