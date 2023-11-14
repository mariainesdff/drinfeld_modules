**Xavier's notes on multiplication for SkewMonoidAlgebra**

In July, we have done the base case of SkewPoly. In this case, the multiplication was : `⟨fun f g => f.sum fun a₁ b₁ => g.sum fun a₂ b₂ => single (a₁ + a₂) (b₁ * (φ^[a₁] b₂))⟩`.

 - The first difference in MonoidAlgebras is that the monoid is not necessarily $\mathbb{N}$. This means that we will at least need to change the multiplication so that we drop this requirement.
   This could look like $(a_1,b_1)\cdot (a_2,b_2)= (a_1 + a_2, b_1 \cdot φ(a_1, b_2))$ where the map $\varphi: G \times k \to k$ respects the following condition for associativity to hold:
   $$\varphi(a_1,b_1\varphi(a_2,b_2))=\varphi(a_1,b_1)\varphi(a_1+a_2,b_2).$$

 - The first proposed multiplication is a nice genelisation for Monoid Algebras but it does not support the multiplication of Ore extensions. Indeed in general for Ore extension the
   multiplication is given by $x\cdot b = \varphi(b)x + \delta(b)$. This means that the the multiplication of two monomials is not a monomial anymore. If
   $\varphi_{l,k,n}(b)$ is one of the ${n \choose k}$ choice of $k$ applications of $\varphi$ and $n-k$ applications of $\delta$ on $b$ (something like $\varphi_{1,3,4}(b) =
    \varphi(\varphi(\delta(\varphi(b)))) $) so that in general:
   $$x^n b = \sum_{k=0}^n f_{k,n}(b) x^k  \text{ where } f_{k,n}(b) = \sum_{l=0}^{n \choose k} \varphi_{l,k,n}(b).$$
   For example, $$f_{1,3}(b) = \sum_{l=0} ^ {3 \choose 1} \varphi_{l,1,3}(b) = \varphi(\delta(\delta(b)))+\delta(\varphi(\delta(b)))+\delta(\delta(\varphi(b))). $$


----------
Could we define $f_{k,n}$ recursiely?:
  - We have that $f_{0,0}(d) = d$, $f_{0,1}(d) = \delta(d)$ et $f_{1,1}(d) = \varphi(d)$.
  - Now(*) we take $f_{k,n}(d) = \delta(f_{k,n-1}(d))+\varphi(f_{k-1,n-1}(d))$
This would work if the maps were additive morphisms and with some handeling of side conditions.

---------
In any case, the definition $x\cdot b = \varphi(b)x + \delta(b)$ doesn't generalise to our case of MonoidAlgebras. Since the monoid is not necessarily $\mathbb{N}$; we are missing information
as this multiplication doesn't extend uniquely to the monoid as it is not necessarily cyclic.

--------
In formalisation the skewed monoid algebra, I am finding it difficult to specify the right morphisms.
For exemple I would like to have a morphism between $G$ and $End(k)$ where $G$ a is Monoid and $End(k)$ is the monoid of ring endomorphisms. (We discussed this on November 3rd.)

