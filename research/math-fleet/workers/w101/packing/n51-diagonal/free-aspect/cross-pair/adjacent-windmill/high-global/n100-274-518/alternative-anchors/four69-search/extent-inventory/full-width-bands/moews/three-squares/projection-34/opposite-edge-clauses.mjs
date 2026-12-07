export function boundaryClauses(side,labels,depth=2,horizon=Math.floor((side-Math.max(...labels)-2)/2)) {
 const n=labels.length,field=new Int16Array(side+1),bucket=Array.from({length:161},()=>[]),path=[];
 const bit=labels.map((_,i)=>1n<<BigInt(i)),w=labels.flatMap(k=>[k,k+1]),h=labels.flatMap(k=>[k+1,k]);
 function list(i,sum,mask){if(sum)bucket[sum].push([mask,path.slice()]);for(let j=i;j<n&&sum+labels[j]<=160;j++)for(const c of [2*j,2*j+1])if(sum+h[c]<=160){path.push(c);list(j+1,sum+h[c],mask|bit[j]);path.pop();}}
 list(0,0,0n);const full=(1n<<BigInt(n))-1n;
 function run(root,maxLeaves=6000){let firstMask=0n;for(const c of root){firstMask|=bit[c>>1];field[w[c]]+=h[c];}
  let required=full,initial=null,pairs,leaves=0,skipped=false;function accept(used){const aux=used^firstMask;required&=aux;
   if(initial===null){initial=[];for(let i=0;i<n;i++)if(bit[i]&aux)initial.push(i);pairs=initial.map(()=>full);}
   for(let j=0;j<initial.length;j++)if(!(aux&bit[initial[j]]))pairs[j]&=aux;
   if(++leaves>maxLeaves)skipped=true;}
  function visit(from,remaining,used){if(skipped)return;let x=from;while(x<=horizon&&!field[x])x++;if(!remaining||x>horizon){accept(used);return;}
   const d=field[x];if(d>=bucket.length){accept(used);return;}field[x]=0;for(const[m,cs]of bucket[d])if(!(used&m)&&cs.every(c=>x+w[c]<=side)){
    for(const c of cs)field[x+w[c]]+=h[c];visit(x+1,remaining-1,used|m);for(const c of cs)field[x+w[c]]-=h[c];if(skipped)break;}field[x]=d;}
  visit(1,depth,firstMask);for(const c of root)field[w[c]]-=h[c];if(skipped)return{root:firstMask,required:0n,pairs:[],skipped,leaves};
  if(!leaves)return{root:firstMask,impossible:true,leaves};const edges=new Map();for(let j=0;j<initial.length;j++){const i=initial[j];if(required&bit[i])continue;for(let k=0;k<n;k++)if(k!==i&&(pairs[j]&bit[k])&&!(required&bit[k]))edges.set([Math.min(i,k),Math.max(i,k)].join(','),bit[i]|bit[k]);}
  return{root:firstMask,required,pairs:[...edges.values()],skipped:false,leaves};
 }
 return{run};
}
