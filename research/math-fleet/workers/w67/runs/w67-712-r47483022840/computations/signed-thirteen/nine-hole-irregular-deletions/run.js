const fs=require("node:fs"),path=require("node:path"),{words,parseDirections,liftMarked}=require("./lift"),{restore170}=require("./terminal");
function run(E,H,target,start=0,stop=1e6,interval=20){const file=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
 const P=words(file("E"+E+"-H"+(E===100?5:H)+".txt")),directions=parseDirections(E,H,P,E===99?file("E99-rows.tsv"):null);
 const chunks=[];for(let m=start;m<Math.min(stop,directions.length);m+=interval){const z=liftMarked(P,directions,H,target,m,Math.min(m+interval,stop,directions.length)),final={},examples=[];for(const c of z.out){const r=restore170(c,target);for(const[k,v]of Object.entries(r.stats))final[k]=(final[k]||0)+v;if(r.accepted.length)examples.push({parent:c,accepted:r.accepted});}
  const piece={start:m,stop:z.stats.stop,eligible:z.stats.eligible,parents:z.out.length,final,examples};chunks.push(piece);
  if(process.env.PROGRESS)console.error(JSON.stringify(piece));}
 return {E,H,target,oldTotal:directions.length,start,stop:Math.min(stop,directions.length),chunks};}
if(require.main===module){const args=process.argv.slice(2).map(Number);console.log(JSON.stringify(run(...args)));}module.exports={run};
