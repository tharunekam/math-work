import {readFileSync} from "node:fs";
import {q,period,data,labels,add,minus,logarithmTable} from "./field-presentation-ranks.mjs";
function hostScreen(modulus,field,hosts) {
  const {exp,log}=field;
  const powers=new Uint16Array(2*period);
  powers.set(exp);powers.set(exp,period);
  const mul=(a,b)=>a && b ? powers[log[a]+log[b]] : 0;
  const div=(a,b)=>{if(!b)throw Error('Repeated square');return a?powers[period+log[a]-log[b]]:0;};
  const sub=(a,b)=>add(a,minus[b]),square=Uint16Array.from({length:q},(_,x)=>mul(x,x));
  const newton=(nodes,values)=>{
    const c=values.slice();
    for(let k=1;k<c.length;k++)for(let j=c.length-1;j>=k;j--)
      c[j]=div(sub(c[j],c[j-1]),sub(nodes[j],nodes[j-k]));
    return c;
  };
  const at=(nodes,c,z)=>{
    let v=c.at(-1);
    for(let i=c.length-2;i>=0;i--)v=add(c[i],mul(v,sub(z,nodes[i])));
    return v;
  };
  const observed = [0,...data.map(r=>r[0])], z=observed.map(x=>square[x]);
  const a=newton(z,[0,...data.map(r=>r[1])]);
  const base=new Uint16Array(q),vanish=new Uint16Array(q);
  for (let x=0;x<q;x++)if(x<=minus[x]) {
    const y=square[x];base[x]=base[minus[x]]=at(z,a,y);
    let prod=1;for(const point of z)prod=mul(prod,sub(y,point));
    vanish[x]=vanish[minus[x]]=prod;
  }
  for(const[x,y]of data)if(base[x]!==y||vanish[x]!==0)throw Error('Bare interpolation failed');
  const trials=Array.from({length:q-1},(_,i)=>i+1).filter(x=>x<minus[x]&&!labels.has(x));
  const verdict=[];
  for(const [id,table] of hosts) {
    const added=table.filter(([x])=>!labels.has(x));
    if(added.length!==10)throw Error('native extension count');
    const nodes=added.map(([x])=>square[x]),v=added.map(([x,t])=>div(sub(t,base[x]),vanish[x])),r=newton(nodes,v);
    const evaluate=x=>add(base[x],mul(vanish[x],at(nodes,r,square[x])));
    if(!table.every(([x,t])=>evaluate(x)===t))throw Error('Native interpolation failed');
    let hit;
    for(const x of trials){
      const t=evaluate(x);if(t===0)continue;
      for(const step of [t,minus[t]]){
        const y=add(x,step),w=evaluate(y);
        if(w!==t){hit=[id,x,t,y,w];break;}
      }
      if(hit)break;
    }
    if(!hit)throw Error('A polynomial passed the signed self-invariance test on the screened free directions');
    verdict.push(hit);
  }
  return {p:modulus,verdict};
}

const lines=readFileSync(process.argv[2],"utf8").trimEnd().split("\n");
const hosts=lines.map(line=>{
  const parts=line.trim().split(/\s+/).map(Number),id=parts.shift();
  if(parts.length!==26||!Number.isSafeInteger(id))throw Error("Invalid signed table");
  return [id,Array.from({length:13},(_,i)=>[parts[2*i],parts[2*i+1]])];
});
if(hosts.length!==515||new Set(hosts.map(r=>r[0])).size!==515)throw Error("Wrong native roster");
let count=0;
for(let p=1;p<q;p++){
  const field=logarithmTable(p);if(!field)continue;
  const {verdict}=hostScreen(p,field,hosts);
  const row=Buffer.alloc(verdict.length*10);
  let offset=0;
  for(const v of verdict)for(const k of v){row.writeUInt16LE(k,offset);offset+=2;}
  process.stdout.write(row);
  count++;
}
if(count!==312)throw Error("Wrong field roster");
