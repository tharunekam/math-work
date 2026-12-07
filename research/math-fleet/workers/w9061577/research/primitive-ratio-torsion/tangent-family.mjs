// Run node tangent-family.mjs; the coefficients are ordered by increasing degree.
const polynomials=[["-1521108","-4462494","-10990722","-683901"],["-90938076","-267439776","-525245469","-868247343"],["-18067836","241880190","524608608","868162656"],["25167564","-69427848","-211408815","49881057"]].map(a=>a.map(BigInt));
const certificates=[{"index":1,"bez":["114772440742232236172295903482245035003792","-89758616431382396688408363365955580","-165120703189765473081488096487176769","-1469928877795926504187855020374054571","-3064921470297873170579994797070666","-17347259537544462304780237417428100","-1095030460116567381950556679307967"],"factors":[["2",4],["3",2],["29",4],["139",1],["163",3],["6977",1],["268309961701373036633",1]]},{"index":2,"bez":["80129955815129337754653659263317834203136","-210728638130904591076035401227906984","-802292649357736772102755124217586552","-1061729792628648681170618769856086106","3655301656689166156526687793272178","14130896023349158487599758289035220","887277591135426443631950091506271"],"factors":[["2",19],["3",10],["7",3],["29",1],["139",1],["6977",1],["268309961701373036633",1]]},{"index":3,"bez":["1094350596551714635738259882155848846000","-7707382824740881044416680905024","-95649628929339692169748341803","-27128474542610398887512990479","-9931817596076244778857034043234","2645661906944044688494945640492","219079562012655949668414534717"],"factors":[["2",4],["3",3],["5",3],["29",1],["139",4],["6977",1],["268309961701373036633",1]]}];
const roots=[[29n,24n],[139n,96n],[163n,56n],[6977n,3591n],[268309961701373036633n,81068105449397750045n]];
const evalAt=(a,t)=>a.reduceRight((s,x)=>s*t+x,0n);
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const parity=a=>(a%8n+8n)%8n;
const check=(b,s)=>{if(!b)throw Error(s);};
for(const [m,x] of roots)check((x**3n-x-210768n)%m===0n,'root');
const direction=[-135n,121n,17n],offset=[-137n,-82n,117n],seed=[-72n,-67n,96n];
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
const gradient=seed.map(x=>3n*x*x-1n);
check(dot(gradient,direction)===0n&&dot(gradient,offset)===0n,'tangent');
for(const z of certificates){
 const factors=z.factors.reduce((a,[p,e])=>a*BigInt(p)**BigInt(e),1n);
 check(factors===BigInt(z.bez[0]),'factors');
}
for(let i=0n;i<10n;i++){
 const v=direction.map((a,k)=>i*a+offset[k]);
 const dc=v.reduce((s,x)=>s+x**3n,0n);
 const h=dot(seed,v.map(x=>x*x));
 const [c,...u]=polynomials.map(p=>evalAt(p,i));
 check(dc===c&&u.every((x,k)=>x===seed[k]*c-3n*v[k]*h),'source cubic');
 check(u.reduce((s,x)=>s+x**3n-x*c*c,0n)===210768n*c**3n,'surface identity');
 for(const z of certificates){
  const b=z.bez.map(BigInt),k=z.index%3,j=(z.index+1)%3;
  check(evalAt(b.slice(1,4),i)*c+evalAt(b.slice(4),i)*(u[k]+u[j])===b[0],'Bezout');
 }
}
const samples=[];
for(let i=1n;i<=10n;i++){
 const t=280n*i,[c,...u]=polynomials.map(p=>evalAt(p,t)),g=gcd(u[1],u[2]);
 check([c,...u].every(x=>parity(x)===4n)&&c%5n!==0n&&c%7n!==0n,'ready');
 if(i<=3n)samples.push({t:String(t),u:String(u[1]/g),v:String(u[2]/g)});
}
check(samples[0].u!==samples[1].u&&samples[0].v!==samples[1].v,'nonconstant sample');
console.log(JSON.stringify({target:8782,source:seed.map(String),gradient:gradient.map(String),
 directions:[direction,offset].map(a=>a.map(String)),progression:'t=280m, m>=1',
 coefficientIdentities:'ten arguments for polynomial identities of degree at most nine',
 bezout:certificates.map(z=>z.bez[0]),roots:roots.map(a=>a.map(String)),samples},null,2));
