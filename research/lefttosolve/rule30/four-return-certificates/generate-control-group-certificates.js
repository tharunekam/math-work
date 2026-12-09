'use strict';
function groupOrder(width, externalLength, controlledWords){
  const n=2**width, mask=n-1,identity=Uint16Array.from({length:n},(_,i)=>i);
  const product=(a,b)=>{const c=new Uint16Array(n);for(let i=0;i<n;i++)c[i]=a[b[i]];return c;};
  const inverse=a=>{const v=new Uint16Array(n);for(let j=0;j<n;j++)v[a[j]]=j;return v;};
  const first=a=>{for(let j=0;j<n;j++)if(a[j]!==j)return j;return n;};
  function physical(w,t,x){for(let i=0;i<t;i++){const d=w%3;w=Math.floor(w/3);x=(x^((x<<1)|(x<<2)|(d===2?3:d)))&mask;}return x;}
  const recipes=[];
  const undo=p=>p.slice().reverse().map(j=>-j);
  const input=controlledWords||Array.from({length:3**externalLength},(_,i)=>i),sgs=[],selected=[];
  function tables(){
    const chain=[];for(let i=0;i<n;i++){
      const gs=sgs.filter(e=>e.at>=i).map(e=>e.map),forward=new Map([[i,identity]]),back=new Map([[i,identity]]),points=[i],paths=new Map([[i,[]]]);
      for(let m=0;m<points.length;m++){const b=points[m];for(const s of gs){const v=s[b];if(forward.has(v))continue;const tr=product(s,forward.get(b));forward.set(v,tr);back.set(v,inverse(tr));paths.set(v,[...paths.get(b),sgs.findIndex(x=>x.map===s)+1]);points.push(v)}}
      chain.push({gs,forward,back,points,paths});
    }
    return chain;
  }
  function sift(a,i,chain){const extra=[];
    for(let j=i;j<n;j++){const v=a[j];if(v===j)continue;const b=chain[j].back.get(v);if(!b)return{at:j,map:a,extra};extra.push(...undo(chain[j].paths.get(v)));a=product(b,a);}
    return null;
  }
  let chain=tables(),schreierTests=0;
  for(const w of input){
    const g=Uint16Array.from(identity,x=>physical(w,externalLength,x));let rem=sift(g,0,chain);if(!rem)continue;
    recipes.push({input:w,tail:rem.extra});sgs.push(rem);selected.push(w);
    for(;;){
      chain=tables();let changed=false;
      findWitness:for(let i=n-1;i>=0;i--){
        const c=chain[i];for(const b of c.points)for(const q of c.gs){
          const b1=q[b],h=product(c.back.get(b1),product(q,c.forward.get(b)));schreierTests++;
          if(first(h)===n)continue;
          const v=sift(h,i+1,chain);if(!v)continue;recipes.push({word:[...c.paths.get(b),sgs.findIndex(x=>x.map===q)+1,...undo(c.paths.get(b1)),...v.extra]});sgs.push(v);changed=true;break findWitness;
        }
      }
      if(!changed)break;
    }
  }
  const orbit_sizes=chain.map(c=>c.points.length),order=orbit_sizes.reduce((a,b)=>a*BigInt(b),1n);
  return{width,word_length:externalLength,words_tested:input.length,orbit_sizes,order:order.toString(),log2_order:order.toString(2).length-1,recipes,retained_input_words:selected,strong_generators:sgs.length,schreier_checks:schreierTests};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(groupOrder(Number(process.argv[2]),Number(process.argv[3])),null,2));
