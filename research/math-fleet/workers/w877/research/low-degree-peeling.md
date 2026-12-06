# The cost of removing vertices of small current degree

In a four-cycle-free graph with independence number $a$, repeatedly delete one vertex whose current degree is less than an integer $h\ge2$. Let $K$ be the number deleted. Then
$$K\le 192 a h/\log_2(4h).$$
The vertices left over induce a graph of minimum degree at least $h$, or the empty graph.

To prove this, first consider any four-cycle-free graph $J$ with maximum degree at most a real number $D\ge2$. Choose an independent set $I$ uniformly from all independent sets. For a vertex $v$, condition on the intersection of $I$ with the complement of its closed neighborhood. Among the neighbors of $v$, let $z$ be the number compatible with the conditioning. The graph on these vertices consists of a matching and isolated vertices, since a two-edge path in the neighborhood would give a four-cycle through $v$.

Let $M$ count independent choices on these available neighbors. The choice using $v$ is unique and there are $M\le2^z$ choices omitting it. Conditional on omission, each isolated vertex is chosen with probability $1/2$ and each endpoint of a matching edge with probability $1/3$. Omission has probability $M/(1+M)\ge1/2$. Thus the conditional probability of choosing $v$ is at least $1/(1+2^z)$, and the expected number of selected neighbors is at least $z/6$.

If $z\le(\log_2D)/2$, the first bound is at least $1/(1+\sqrt D)\ge (\log_2D)/(12D)$. For example $\log_2 D\le 2\sqrt D$ for $D\ge2$ and $1+\sqrt D\le2\sqrt D$. Otherwise the expected neighbor count divided by $D$ exceeds $(\log_2D)/(12D)$. Average over the conditioning and sum over $v$. The sum of the vertex probabilities and the neighbor expectations divided by $D$ is at most $2\mathbb E|I|$, giving
$$ \alpha(J)\ge |J|\log_2D/(24D). $$

In the graph induced by the $K$ removed vertices, each vertex has fewer than $h$ neighbors later in the deletion order. Its average degree is smaller than $2h$ for $K>0$. At least $K/2$ vertices have degree at most $4h$ and induce a graph with maximum degree at most $4h$. Apply the preceding inequality to that graph and use its independence number at most $a$.
