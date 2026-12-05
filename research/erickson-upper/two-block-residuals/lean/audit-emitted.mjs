import { readdirSync, readFileSync } from "node:fs";

function auditEmitted(packet,source) {
  const assert=(v,msg)=>{if(!v)throw Error(msg);};
  const gaps=new Set(packet.gaps), skipped=new Set([...packet.uniformFourTargets,16]);
  const targets=[...new Set(packet.gaps.flatMap(j=>[j+1,j+2]))].sort((a,b)=>a-b);
  const keyForm=(c,m)=>c+','+m;
  const eligible=(m,a,b)=>!skipped.has(m)&&(!gaps.has(m-1)||a)&&(!gaps.has(m-2)||b);
  const payload=source['Palette432Masks.lean'];
  const masks=[...payload.matchAll(/\| (false|true), (false|true) => (0x[\da-f]+)/g)];
  assert(masks.length===4,'flag truth table');
  for(const [,a,b,lit] of masks){
    let exact=0n;for(const m of targets)if(eligible(m,a==='true',b==='true'))exact|=1n<<BigInt(m);
    assert(exact===BigInt(lit),'incorrect mask '+a+' '+b);
  }
  const concrete=new Map();
  for(const [filename,body] of Object.entries(source)){
    if(!/^Palette432Part\d+\.lean$/.test(filename))continue;
    for(const row of body.matchAll(/theorem cover_(\d+) : Covered (\d+) (0x[\da-f]+) :=\s*\n([^\n]+)/g)){
      const [_,name,lit,hex,proof]=row,c=Number(lit),mask=BigInt(hex);
      assert(Number(name)===c&&!concrete.has(c),'repeated or mismatched row');
      let used=0n, witnesses=0, occupancies=0;
      for(const term of proof.matchAll(/\(checked \(w:=⟨(\d+),(\d+),(\d+),⟨([\d,]+)⟩⟩\) \(mask:=(0x[\da-f]+)\) \(by decide \+kernel\)\)/g)){
        const [,av,bv,dv,modes,tHex]=term,[a,b,d]=[+av,+bv,+dv],role=modes.split(',').map(Number),assigned=BigInt(tHex);
        assert(role.length===9&&role.every(v=>0<=v&&v<=2)&&a+b+d<=2*c,'invalid template');
        assert((assigned&used)===0n&&assigned>0n,'duplicate template assignments');
        for(let x=0;x<=a;x++)for(let y=0;y<=b;y++)for(let z=0;z<=d;z++){
          const sizes=[x*(x-1)/2,x,y*(y-1)/2,y,z*(z-1)/2,z,x*y,x*z,y*z];
          const mass=1+sizes.reduce((n,s,i)=>n+(role[i]===0?0:role[i]===1?Math.min(s,1):s),0);
          if(x===a&&y===b&&z===d)assert(mass===c,'not an exact full palette');
          assert(((assigned>>BigInt(mass))&1n)===0n,'forbidden subpalette');
          occupancies++;
        }
        used|=assigned;witnesses++;
      }
      assert(used===mask&&proof.split('(union ').length-1===witnesses-1,'union coverage mismatch');
      concrete.set(c,{mask,witnesses,occupancies});
    }
  }
  const rows=[...source['Palette432Rows.lean'].matchAll(/⟨(\d+), (empty |cover_)(\d+)⟩/g)];
  assert(rows.length===targets.length,'wrong number of rows');
  let totalPairs=0,totalWitnesses=0,totalOccupancies=0;
  rows.forEach((r,i)=>{
    const c=Number(r[1]),entry=concrete.get(c);
    assert(c===targets[i]&&c===Number(r[3]),'row key');
    assert((r[2]==='cover_')===Boolean(entry),'wrong row theorem');
    let expect=0n;
    for(const m of targets)if(m<c&&eligible(m,gaps.has(c-1),gaps.has(c-2))){expect|=1n<<BigInt(m);totalPairs++;}
    assert(expect===(entry?.mask??0n),'incomplete target coverage at c='+c);
    totalWitnesses+=entry?.witnesses??0;
    totalOccupancies+=entry?.occupancies??0;
  });
  assert(concrete.size===417&&totalPairs===31046&&totalWitnesses===1583&&totalOccupancies===764609,'wrong totals');
  return {keys:rows.length,nonempty:concrete.size,pairs:totalPairs,witnesses:totalWitnesses,occupancies:totalOccupancies};
}

const here=new URL("./",import.meta.url);
const packet=JSON.parse(readFileSync(new URL("../packet.json",here),"utf8"));
const files=Object.fromEntries(readdirSync(here).filter(n=>n.endsWith(".lean")).map(n=>[n,readFileSync(new URL(n,here),"utf8")]));
console.log(JSON.stringify(auditEmitted(packet,files)));
