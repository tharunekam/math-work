import {readFileSync} from "node:fs";
function checkTree(source,types) {
  return types.map((T,t)=>{
    const tag='private theorem norm'+t+' ',start=source.indexOf(tag);
    const body=source.indexOf('    : False := by\n',start);
    const stop=source.indexOf('\ntheorem impossible'+t+' ',body);
    if(start<0||body<0||stop<0)throw Error('Missing typed rule');
    const l=source.slice(body+'    : False := by\n'.length,stop).trimEnd().split('\n');
    let pos=0,leaves=0,branches=0,worlds=0;
    const states=[0,-1,-1,-1,-1,-1,-1,-1];
    const read=(depth)=>{
      if(pos>=l.length)throw Error('Truncated certificate');
      const line=l[pos++],lead=' '.repeat(2*Math.max(depth,1))+(depth?'· ':'');
      if(!line.startsWith(lead))throw Error('Tree indentation');
      const q=line.slice(lead.length);
      const split=q.match(/^rcases five_values c([1-7]) with rfl \| rfl \| rfl \| rfl \| rfl$/);
      if(split){
        const idx=Number(split[1]);
        if(states[idx]!==-1)throw Error('Duplicate split');
        branches++;
        for(let c=0;c<5;c++){states[idx]=c;read(depth+1);states[idx]=-1;}
        return;
      }
      const fail=q.match(/^exact \(by decide : ¬ adjacent ([0-4]) ([0-4])\) e([0-7])([0-7])$/);
      if(!fail)throw Error('Unexpected typed terminal '+q);
      const [a,b,i,j]=fail.slice(1).map(Number);
      if(!(T.canonicalAdjacency[i]>>j&1)||states[i]!==a||states[j]!==b||
         Math.abs(a-b)===1||Math.abs(a-b)===4)throw Error('False contradiction');
      leaves++;worlds+=5**states.filter(x=>x<0).length;
    };
    read(0);
    if(pos!==l.length||worlds!==5**7)throw Error('Coverage mismatch');
    return {type:T.code,branches,leaves,normalizedColorings:worlds};
  });
}
const source=readFileSync(process.argv[2],"utf8");
const certificate=JSON.parse(readFileSync(process.argv[3],"utf8"));
console.log(JSON.stringify(checkTree(source,certificate.obstructionTypes)));
