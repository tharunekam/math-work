import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {sequenceFloorplan} from "../n51-diagonal/sequence_pair_floorplan.mjs";
import {orientByChains, geometryOrders} from "../n51-diagonal/orient_sequence_chain.mjs";
import utils from "../n48-28-196/search_maxrects.cjs";
import support from "./search_maxrects.cjs";

const [input,name,mode,out,seedText,budgetText,restartsText] = process.argv.slice(2);
const dir = path.dirname(fileURLToPath(import.meta.url));
const cases = ["cases.json","additional-cases.json"].flatMap(f =>
  JSON.parse(fs.readFileSync(path.join(dir,f),"utf8")).cases);
const selected = cases.find(c=>c.name===name);
const report=JSON.parse(fs.readFileSync(input,"utf8"));
const previous=(report.results??[report]).find(r=>r.name===name);
const budget=Number(budgetText),seed=Number(seedText),restarts=Number(restartsText??1);
if(!selected || !previous || !["anneal","orders"].includes(mode) || !out ||
    !Number.isInteger(budget) || budget<1 || !Number.isInteger(seed) ||
    !Number.isInteger(restarts) || restarts<1) {
  throw Error("Usage: node search_orders.mjs INPUT CASE {anneal|orders} OUTPUT SEED BUDGET [RESTARTS]");
}
const tiles=selected.residual, side=selected.side;
const rows=(previous.best_all_tiles??previous.bestLayout).slice().sort((a,b)=>a[0]-b[0]);
let candidate=null, result;
if(mode==="anneal") {
  const orders=previous.bestA?[previous.bestA,previous.bestB]:null;
  const opts={tileKind:"domino",seed,steps:budget,restarts,temperature:orders?2.1:3,
    chainMoves:orders ? .31 : 0, initialOrders:orders};
  result={opts,...sequenceFloorplan(side,tiles,rows,opts)};
  if(result.full)candidate=result.bestLayout;
} else {
  const random=utils.randomGenerator(seed),seen=new Set();
  const stats={draws:0,cycles:0,distinct_orders:0,infeasible:0,unknown:0,nodes:0};
  for(let i=0;i<budget;i++) {
    const release=[0,.025,.05,.1,.2,.35,.55][i%7];
    const ord=geometryOrders(rows,{random,jitter:i===0?0:55,release});
    stats.draws++;
    if(!ord){stats.cycles++;continue;}
    const key=ord.join("/");
    if(seen.has(key))continue;
    seen.add(key);stats.distinct_orders++;
    const fit=orientByChains(tiles,...ord,side,{tileKind:"domino",cap:80000,
      preferred:rows.map(t=>Number(t[3]>t[4]))});
    stats.nodes+=fit.stats.nodes;
    if(fit.status==="WITNESS"){candidate=fit.witness;break;}
    if(fit.status==="UNKNOWN")stats.unknown++;else stats.infeasible++;
  }
  result={seed,budget,stats};
}
const record={name,...result};
if(candidate) {
  const pieces=candidate.map(([k,x,y,width,height])=>({k,x,y,width,height}));
  Object.assign(record,{side,tiles,area:side*side,status:"WITNESS",missing:[],pieces});
  record.verification=support.checkCase(selected,record);
}
fs.writeFileSync(out,JSON.stringify(record,null,2)+"\n");
