"use strict";
function inspectPacket(tape,fuel,stats,depth=0){
 if(fuel===0)throw Error("A packet exhausted its structural recursion bound");
 if(tape&1n){const pos=Number((tape>>1n)&255n);if(pos>=218)throw Error("Branch outside board");stats.tree_splits++;stats.packet_depth=Math.max(stats.packet_depth,depth+1);const l=inspectPacket(tape>>9n,fuel-1,stats,depth+1);return inspectPacket(l,fuel-1,stats,depth+1);}
 const g=Number((tape>>1n)&7n), h=Number((tape>>4n)&31n),w=Number((tape>>9n)&2047n),rest=tape>>20n,c=rest&((1n<<BigInt(w))-1n);stats.packet_leaves++;stats.max_tape_field=Math.max(stats.max_tape_field,w);stats.max_propagation_height=Math.max(stats.max_propagation_height,h);stats.max_lane_exponent=Math.max(stats.max_lane_exponent,g);stats.propagation_height_distribution[h]=(stats.propagation_height_distribution[h]||0)+1;stats.max_terminal_code=Math.max(stats.max_terminal_code,c.toString(2).length);return rest>>BigInt(w);
}
function inventory(text){
 const matches=[...text.matchAll(/^\(chunk (\d+) (0x[0-9a-f]+)/gm)], explicit=[...text.matchAll(/^\(br (\d+)\s*$/gm)];const stats={packet_roots:matches.length,source_branches:explicit.length,tree_splits:0,packet_depth:0,packet_leaves:0,max_tape_field:0,max_propagation_height:0,max_lane_exponent:0,max_terminal_code:0,propagation_height_distribution:{},max_root_bits:0,nonzero_suffix_roots:0};
 for(const m of matches){const t=BigInt(m[2]);stats.max_root_bits=Math.max(stats.max_root_bits,t.toString(2).length);const suffix=inspectPacket(t,Number(m[1]),stats);if(suffix!==0n)stats.nonzero_suffix_roots++}
 if(stats.packet_leaves!==stats.tree_splits+stats.packet_roots)throw Error("Broken binary-tree identity");return stats;
}
if(require.main===module){const r=inventory(require("node:fs").readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(r,null,2));}
module.exports=inventory;
