"use strict";
function measureLeaf(reader,math,comp) {
 const root={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};const stack=[[root,null]];const c={nodes:0,zero_priced:0,zero_priced_leaf:0,safe_uniform:0,safe_multiple:0,safe_power_pair:0,safe_exact_singletons:0,zero_new_children:0,duplicate_exact:0,duplicate_exponent_states:0,repeated_leaf:0,counts_by_factor:{}},identities=new Map();let args;reader.observe=(_,p,a)=>args=a;
 const ceil=(a,b)=>(a+b-1n)/b,max=(a,b)=>a>b?a:b;
 while(stack.length){const [st,parent,covered]=stack.pop(),w=reader.step(st,parent);c.nodes++;if(covered)c.removable_descendants=(c.removable_descendants??0)+1;let prunable=false;
  const xs=st.X.map(BigInt),b=BigInt(st.b),D=BigInt(st.D),scaleExp=BigInt(D.toString(2).length-1),K=math.K(st),key=(K<<8n)+scaleExp;
  // b is the maximum factor, so c and X are uniquely encoded in the odd integer K.
  const last=identities.get(key)??0n,lev=1n<<BigInt(st.level);if(last){c.duplicate_exponent_states++;if(last&lev)c.duplicate_exact++;if(!w.children.length)c.repeated_leaf++}
  identities.set(key,last|lev);
  if(!w.terminal&&!st.c){
   c.zero_priced++;if(!w.children.length)c.zero_priced_leaf++;
   const {H,scale:M}=args,t=2n*M,z=b+1n;
   const e=[7,13,17,19,31,61,89].find(v=>(1n<<BigInt(v))-1n>=z);
   const base=ceil(t,H-1n),lo=ceil(t,b);
   const c0=xs.map(()=>max(base,lo));
   const m0=xs.map(x=>max(base,ceil(t,z<=2n*x-1n?2n*x-2n:2n*x*ceil(z+1n,2n*x)-2n)));
   const lower=xs.map((x,i)=>{
    let v=2n*x;while(v-1n<z)v*=2n;
    const others=xs.filter((_,j)=>j!==i),min=others.length?others.reduce((a,b)=>a<b?a:b):null;
    const pairs=min?ceil(M,max(z,2n*x*min-1n)-1n):0n;
    let qp=v;while(qp-1n<=H&&comp(qp-1n))qp*=2n;
    return [max(base,max(ceil(t,v-2n),pairs)),max(base,max(qp-1n>H?0n:ceil(t,qp-2n),pairs))];
   });
   for(const [i,ps]of [c0,m0,lower.map(r=>r[0]),lower.map(r=>r[1])].entries()){
    if(math.budget(st,2n*K,M,z,H,e,[base,...ps])){
      c[['safe_uniform','safe_multiple','safe_power_pair','safe_exact_singletons'][i]]++;
      if(w.children.length){c.zero_new_children++;prunable=true;}
    }
   }
  }
  if(prunable&&!covered)c.topmost_prunes=(c.topmost_prunes??0)+1;for(let i=w.children.length-1;i>=0;i--)stack.push([w.children[i],w.z,prunable||covered]);
 }
 c.unique_by_exponent_and_support=identities.size;return c;
}
module.exports={measureLeaf};
