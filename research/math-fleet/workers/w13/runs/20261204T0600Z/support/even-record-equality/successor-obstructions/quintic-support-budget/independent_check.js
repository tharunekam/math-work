const W=360360;
const gcd=(a,b)=>b?gcd(b,a%b):a;
const pow=(a,b,m)=>{let z=1;while(b){if(b%2)z=z*a%m;a=a*a%m;b=Math.floor(b/2)}return z};
const tau=n=>{let t=1;for(let p=2;p*p<=n;p++){let k=1;while(n%p===0){n/=p;k++}t*=k}return n>1?2*t:t};
const bits=m=>[0,1,2].filter(i=>m&(1<<i));
function solve(q,E,ps){
 let M=W*ps.reduce((a,b)=>a*b),L=W*E/gcd(W,E),cutoff=2*tau(M)-3;
 let rules=Array.from({length:8},()=>new Set());
 // Independently generate each subset's violating shifts from its fixed divisor multiplier.
 for(let m=1;m<8;m++)for(let j=1;j<=cutoff;j++)if((2<<bits(m).length)*tau(gcd(j,W))>j+2)rules[m].add(bits(m).map(i=>j%ps[i]).join(','));
 let groups=new Map();
 for(let a=1;a<L;a+=E){if(gcd(a,L)!==1||pow(a,5,11)!==1)continue;
 let label,allowed;
 if(q===7){if(a%9===1&&a%13===10){label='q7:fixed';allowed=[0]}
 else if([2,5,8].includes(a%9)&&[4,6,10].includes(a%13)){let ok=(7*pow(110*17*a%13,4,13)+2*pow(a%13,5,13))%13===2;label=ok?'q7:free17':'q7:free0';allowed=ok?[0,1]:[0]}
 else continue;
 }else{let opts=[];if(![[5,3],[7,6],[13,6]].every(([p,b])=>a%p===1||a%p===b))continue;for(let p of [5,7,13])if(a%p===1)opts.push(p);if(opts.length>2)continue;label='q11:'+opts.join(',');allowed=Array.from({length:8},(_,i)=>i).filter(i=>bits(i).length<=2-opts.length)}
 if(!groups.has(label))groups.set(label,{label,wheel_classes:0,wheel_representative:a,allowed_masks:allowed,per_wheel_class:{single_impossible:0,support_impossible:0,joint_impossible:0,pass_count:0},support_example:null});groups.get(label).wheel_classes++;
 }
 for(let a=1;a<ps[0];a++)for(let b=1;b<ps[1];b++)for(let c=1;c<ps[2];c++){
 const aa=[a,b,c], single=[],joint=[];
 for(let m=0;m<8;m++){
 const rr=aa.map((a,i)=>(2*pow(a,5,ps[i])+ps[i]-2+(m&(1<<i)?0:q))%ps[i]);
 const hit=s=>rules[s].has(bits(s).map(i=>rr[i]).join(','));
 if([1,2,4].some(hit))continue;single.push(m);if(![3,5,6,7].some(hit))joint.push(m);
 }
 for(let g of groups.values()){
 const s=single.some(m=>g.allowed_masks.includes(m)),j=joint.some(m=>g.allowed_masks.includes(m));
 let h=g.per_wheel_class;if(!single.length)h.single_impossible++;else if(!s){h.support_impossible++;if(!g.support_example)g.support_example={a:aa,single_masks:single.slice()}}else if(!j)h.joint_impossible++;else h.pass_count++;
 }
 }
 return {q,E,p:ps,L,M,cutoff,rule_counts:rules.map(r=>r.size),groups:[...groups.values()].sort((a,b)=>a.label<b.label?-1:1)};
}
function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v!==null&&typeof v==='object')return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v}
console.log(JSON.stringify(canonical([solve(7,560,[17,29,41]),solve(11,144,[17,19,37])])));
