import {readFileSync} from "node:fs";

function matrices(c,ar,br,w){const act=Array.from({length:3},(_,i)=>c>>(3*i)&7),col=Array.from({length:3},(_,j)=>act.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0)),a=Array.from({length:7},(_,i)=>i).filter(k=>!act.includes(k)).filter((_,i)=>(ar>>i)&1),b=Array.from({length:7},(_,i)=>i+1).filter(k=>!col.includes(k)).filter((_,i)=>(br>>i)&1),rows=[...act,...a];for(let i=0;i<3;i++)for(let j=0;j<b.length;j++)rows[i]|=((b[j]>>i)&1)<<(3+j);for(let i=0;i<a.length;i++)rows[3+i]|=((w>>(i*b.length))&((1<<b.length)-1))<<3;return [rows,b.length+3];}
function checkFinal(input,expected){
  const counts={29:0,84:0,85:0},cert=["core\tA_mask\tB_mask\tcross_word\thigh_side\tx\ty\tz\tb\td\tactive_index_y"];
  for(const line of input.trim().split("\n").slice(1)){const [core,ar,br,word,txt]=line.split("\t"),[rows,nb]=matrices(+core,+ar,+br,+word),cols=Array.from({length:nb},(_,j)=>rows.reduce((mask,r,i)=>mask|((1-((r>>j)&1))<<i),0));
    for(const high of txt.split(",").map(Number)){const [g,other]=high===0?[rows,cols]:[cols,rows],T=g.map(w=>7-(w&7)),S=other.map(w=>7-(w&7)),good=[1,2,4].every(k=>T.includes(k))&&T.includes(7)&&T.length===6,abs=[3,5,6].filter(k=>!T.includes(k));if(!good||abs.length!==1||S.length!==7||new Set(S).size!==7)throw Error("signature set");
      let witness=null;for(let y of [1,2,4].filter(q=>(abs[0]&q)!==0)){const x=abs[0]^y,z=7^abs[0],yi=T.indexOf(y),xi=T.indexOf(x);if(yi>=3)continue;for(let b=0;b<other.length;b++)for(let d=0;d<other.length;d++){const hx=g[xi],hy=g[yi];if(!(hx>>b&1)||(hy>>b&1)||(hx>>d&1)||!(hy>>d&1))continue;if((S[b]^S[d])!==(1<<yi))continue;if(!witness)witness=[x,y,z,b,d,yi];}}
      if(!witness)throw Error("no unique distinguishing active witness");counts[core]++;cert.push([core,ar,br,word,high,...witness].join("\t"));
    }
  }
  const out=cert.join("\n")+"\n";if(expected!==null&&out!==expected)throw Error("witness file mismatch");
  return {out,receipt:{checkedByCore:counts,witnesses:cert.length-1,remaining:0}};
}

const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(checkFinal(read("six-active-doubleton-residual.tsv"),read("six-active-terminal-witnesses.tsv")).receipt,null,2));
