// Run: node two-exception-characteristic-costs.mjs two-weighted-exceptions.mjs two-weighted-exceptions.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function run(source,prior,census,one,ternary,odd,extra){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
 const signature=createHash('sha1').update('blob '+Buffer.byteLength(source)+'\0').update(source).digest('hex');if(signature!=='38cdd9366b4fcf09af92a8bd4592814af35d31bb')throw Error('unknown source');
 const generic=new Function(source.slice(source.indexOf('const S='),source.indexOf(' const left=[]'))+'return n=>price(entry(n)).upper};return work')()(census,{});
 function knapsack(values,cap){if(cap<=0n)throw Error('nonpositive mass'); // Sparse arrays omit only zero entries.
  values.sort((a,b)=>a>b?-1:a<b?1:0);let rem=cap,num=0n;for(const v of values){if(rem<=0n)break;const w=min(rem,S);num+=v*w;rem-=w}return ceil(num,cap)
 }
 const surv=census.survival.map(BigInt),ph=[undefined, {...ternary.joint,den:6561},odd.joint.find(x=>x.q===5),odd.joint.find(x=>x.q===7)];
 const abc=Array.from({length:36},(_,i)=>[0n,...[1,2,3].map(j=>surv[j]+BigInt(ph[j].cells[i][0]-ph[j].lower)*S/BigInt(ph[j].den))]);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function estimate(p,T){
  const P=BigInt(p),O=T/gcd(T,12),B=O&-O,axes=[];let rest=O/B;for(const [i,q] of [[1,3],[2,5],[3,7]]){let z=1;while(rest%q===0){z*=q;rest/=q}if(z>1)axes.push([i,z])}if(rest!==1||axes.length>2)throw Error('unsupported dimensions');
  const [i1,u]=axes[0]??[0,1],[i2,v]=axes[1]??[0,1],U=u*u,V=v*v;
  const fib=[0n,1n];for(let i=2;i<12*O;i++)fib.push((fib[i-1]+fib[i-2])%P);
  const byParity=[new Map,new Map];
  for(let h=0;h<6;h++)for(let g=0;g<6;g++){
   if(h%3===0&&g%3===0)continue;const par=Number((h%3)*(g%3)!==0),ac=abc[6*h+g];
   const massU=BigInt(U)*(i1?ac[i1]:S),massV=BigInt(V)*(i2?ac[i2]:S);
   const ys=Array.from({length:O},(_,k)=>fib[2*g+12*k]**2n%P),local=new Map;
   for(let i=0;i<O;i++){const x=fib[2*h+12*i];for(let k=0;k<O;k++){const r=(x+ys[k])%P,b=(i%B)*B+k%B,a=(i%u)*u+k%u,c=(i%v)*v+k%v;
     let rr=local.get(r);if(!rr){rr=new Map;local.set(r,rr)}let cc=rr.get(b);if(!cc){cc=[];rr.set(b,cc)}cc.push([a,c]);
   }}
   for(const [r,map] of local){
    let agg=byParity[par].get(r);if(!agg){agg=[];byParity[par].set(r,agg)}
    for(const cells of map.values()){const rows=new Map,cols=new Map;for(const [a,c] of cells){rows.set(a,(rows.get(a)||0)+1);cols.set(c,(cols.get(c)||0)+1)}
     const eval1=(ns,other,self)=>knapsack([...ns.values()].map(n=>min(S,ceil(BigInt(n)*S*S,other))),self);
     agg.push(min(eval1(rows,massV,massU),eval1(cols,massU,massV)))
    }
   }
  }
  return byParity.map((map,k)=>{const cap=BigInt(16*B*B)*BigInt(one.dyadic_survival[k]);let best=0n,arg='';
   for(const [r,values] of map){const x=knapsack(values,cap);if(x>best){best=x;arg=String(r)}}
   return {upper:String(best),r:arg};
  })
 }
 const supports=[...one.checked_factorizations,...(extra??[])],checked=[];for(const {d,exact} of supports)for(const [p,T] of exact)checked.push({d,p,T,bound:estimate(p,T)});
 const grouped=new Map;for(const r of checked){const bucket=grouped.get(r.d)??[];bucket.push(r);grouped.set(r.d,bucket)}
 const left=[],rejected={};for(const [a,b] of prior.admitted){
  const data=n=>grouped.get(n)??[{p:null,bound:[0,1].map(()=>({upper:String(S)}))}];
  const ca=generic(a),cb=generic(b);let possible=false;
  for(const x of data(a))for(const y of data(b)){if(x.p&&x.p===y.p)continue;
   if([0,1].some(i=>min(ca,BigInt(x.bound[i].upper))+min(cb,BigInt(y.bound[i].upper))>=S))possible=true
  }
  if(possible)left.push([a,b]);else {const k=a===b?'equal':'unequal';rejected[k]=(rejected[k]||0)+1}
 }
 const summary=arr=>[arr.length,arr.reduce((m,z)=>Math.max(m,z[0]),0),arr.reduce((m,z)=>Math.max(m,z[1]),0)];
 return {input:prior.all[0],checked,rejected,all:summary(left),with_seven:summary(left.filter(([a])=>a%7===0)),without_seven:summary(left.filter(([a])=>a%7)),admitted:left}
}
const args=process.argv.slice(2).map(name=>readFileSync(name,'utf8'));console.log(JSON.stringify(run(args[0],...args.slice(1).map(JSON.parse)),null,2));