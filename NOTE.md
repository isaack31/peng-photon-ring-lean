# Une famille de contre-exemples à la borne locale sur la période des photons

> Cette note porte sur le premier profil rationnel. La [variante à couronne lisse](README.md#la-couronne-lisse) et son [manuscrit](output/pdf/photon-ring.pdf) traitent séparément le cas où toutes les violations sont localisées loin de l’orbite.

**Note de recherche du 11 décembre 2026.** On considère la conjecture formulée à la [page 4, équation (19) de Peng, version 1](https://arxiv.org/pdf/2612.07848v1#page=4). On adopte sa lecture littérale pour les trous noirs stationnaires axisymétriques, avec densité d’énergie comobile non négative sur l’orbite. Les métriques statiques sphériques en font partie. La matière est définie par l’équation d’Einstein, sans imposer de lagrangien, d’équation d’état ni de condition d’énergie globale supplémentaire.

## Proposition

Dans cette classe, il existe une famille à un paramètre $b>0$ dont le rapport entre la période circulaire minimale mesurée à l’infini et la circonférence propre de l’orbite vaut

$$
\frac{T_{\min}}{L_{\rm ph}}=\sqrt{\frac{15}{4(1+b)}}.
$$

La densité est strictement positive sur l’orbite pour tout observateur de genre temps. Les quatre conditions d’énergie usuelles y sont vérifiées. La borne proposée échoue pour $b>11/4$. Le rapport tend vers zéro lorsque $b$ croît. La condition d’énergie nulle radiale échoue à tout rayon strictement supérieur à celui de l’orbite.

## 1. Géométrie

On fixe une unité de longueur, $G=c=1$, la signature $(-+++)$ et $G_{\mu\nu}=8\pi T_{\mu\nu}$. Sur le domaine extérieur $r>9$, avec $r$ le rayon aréal, on pose

$$
F=\frac{(r-9)(r-5)}{r^2},\qquad H=1+\frac{b}{1+(r-15)^4},\qquad A=FH,
$$

$$
ds^2=-A\,dt^2+\frac{dr^2}{F}+r^2d\Omega^2 .
$$

Le champ de Killing $\partial_t$ est normalisé à l’infini. En effet $F=1-14/r+45/r^2$ et $H=1+O(r^{-4})$. La masse ADM est 7. Le facteur $H$ varie dans l’extérieur. Le supprimer par un changement constant de l’échelle de temps est impossible.

Dans les notations équatoriales de Peng (15)–(18), $B=0$, $C=r^2$, $\alpha=\sqrt A$ et la vitesse d’entraînement est nulle. Le théorème statique (6)–(7) du même article impose $A=F$ et reste intact. Il n’est pas nécessaire de modifier les résultats sur Kerr–Newman ou sur les métriques de Gürses–Gürsey.

## 2. Horizon des événements pour le bout choisi

On définit l’espace-temps sur $\mathbb R_v\times(0,\infty)_r\times S^2$ par la métrique entrante

$$
ds^2=-FH\,dv^2+2\sqrt H\,dv\,dr+r^2d\Omega^2 .
$$

Sur l’extérieur, $dv=dt+dr/(F\sqrt H)$. La métrique entrante est lisse et lorentzienne sur tout ce domaine étendu, car le déterminant du bloc radial vaut $-H<0$. En particulier, $r=9$ est une hypersurface nulle régulière.

Orientons le temps en déclarant futurs les deux champs nuls $N=-\partial_r$ et $K=\partial_v+(F\sqrt H/2)\partial_r$. Leur produit scalaire est $-\sqrt H$. Pour le vecteur tangent $X$ à une courbe causale future, les deux inégalités $g(X,N)\le0$ et $g(X,K)\le0$ donnent

$$
\dot v\ge0,\qquad \dot r\le \frac{F\sqrt H}{2}\,\dot v .
$$

Aucune division par $\dot v$ n’est requise. Pour $r\ge9$, on a $F\sqrt H/2\le (1+b)(r-9)$. Si une courbe partant de $r\le9$ aboutissait dans l’extérieur, considérons son dernier passage en 9 avant le point d’arrivée. Sur la partie restante,

$$
\frac{d}{d\lambda}\big[(r-9)e^{-(1+b)v}\big]\le0 .
$$

La quantité entre crochets serait positive à l’arrivée après avoir été nulle, ce qui est impossible. La preuve vaut aussi pour les courbes localement lipschitziennes, par continuité absolue sur le segment compact et intégration de l’inégalité presque partout. Le lemme Lean **Peng.no_exit** établit la version différentiable sur un intervalle, y compris le choix du dernier passage.

Réciproquement, depuis chaque point de $r>9$, un rayon sortant atteint l’infini nul futur du bout considéré. Dans l’extérieur, posons $du=dv-2\,dr/(F\sqrt H)$ et $x=1/r$. Alors

$$
x^2 ds^2=-x^2 FH\,du^2+2\sqrt H\,du\,dx+d\Omega^2.
$$

Ici $F=(1-9x)(1-5x)$ et $H=1+bx^4/[x^4+(1-15x)^4]$. La métrique conforme se prolonge régulièrement à $x=0$, bord nul. Les rayons à $u$ et angles constants, $r$ croissant, y aboutissent. Avec énergie de Killing $E>0$, leur paramètre affine vérifie $d\lambda/dr=\sqrt H/E$ et tend donc vers l’infini. Ainsi, dans l’espace-temps spécifié, le passé causal de cet infini nul futur est exactement $r>9$. Son bord est $r=9$. L’argument ne suppose pas de classification de tous les prolongements maximaux possibles.

## 3. Période, géodésique et minimum global

Une trajectoire circulaire équatoriale causale à vitesse angulaire $\omega=d\phi/dt$ satisfait $r^2\omega^2\le A$. La période minimale à rayon fixé est donc $T(r)=2\pi/\sqrt{V(r)}$, où $V=A/r^2$. La symétrie sphérique permet de choisir le plan équatorial. À l’égalité, l’équation géodésique radiale pour la tangente $\partial_t+\omega\partial_\phi$ se réduit à $A'=2r\omega^2$, soit $V'=0$. Les autres composantes de l’accélération s’annulent par stationnarité, circularité et symétrie.

Pour tout $r>9$,

$$
\frac4{3375}-\frac{F}{r^2}
=\frac{(r-15)^2(4r^2+120r-675)}{3375r^4}.
$$

Le second facteur du numérateur est strictement positif. Les deux fonctions positives $F/r^2$ et $H$ prennent leur maximum unique en 15. Il en va donc de même pour leur produit. On a $V'(15)=0$ et $V''(15)=-2(1+b)/84375<0$. L’orbite circulaire est nulle, géodésique et instable. En particulier, le minimum global est atteint.

Puisque $F(15)=4/15$ et $L_{\rm ph}=30\pi$, le rapport vaut $1/\sqrt{A(15)}$, d’où la proposition. Pour $b=4$, il vaut $\sqrt3/2$. L’observateur statique de l’orbite mesure une durée propre $\sqrt{A(15)}T_{\min}=L_{\rm ph}$. **La vitesse locale de la lumière reste égale à 1.**

## 4. Densité et pressions

Pour relier les calculs au certificat, écrivons $a=A$, $f=F$. En posant $c_0=-fa''/(2a)-f'a'/(4a)+f(a')^2/(4a^2)$, les composantes diagonales mixtes de Ricci sont

$$
R^t{}_t=c_0-\frac{fa'}{ra},\qquad
R^r{}_r=c_0-\frac{f'}r,\qquad
R^\theta{}_\theta=R^\phi{}_\phi=\frac{1-f}{r^2}-\frac{f'}{2r}-\frac{fa'}{2ra}.
$$

Les termes non diagonaux sont nuls. En appliquant $G^\mu{}_\nu=R^\mu{}_\nu-\tfrac12 R\delta^\mu{}_\nu$, on obtient

$$
8\pi\rho=\frac{1-F-rF'}{r^2}=\frac{45}{r^4},
\qquad 8\pi(\rho+p_r)=\frac{FH'}{rH}.
$$

Cette densité est aussi celle de la fonction de masse $m=r(1-F)/2=7-45/(2r)$, car $\rho=m'/(4\pi r^2)$. Le référentiel statique est sans flux d’énergie. À $r=15$, $H'=H''=0$. Dans une tétrade orthonormée statique, les composantes **covariantes** de $8\pi T$ valent $\operatorname{diag}(1,-1,1,1)/1125$. Tout observateur unitaire $U$ de genre temps y mesure

$$
8\pi T(U,U)=\frac{1+2[(U^{\hat\theta})^2+(U^{\hat\phi})^2]}{1125}>0 .
$$

L’ambiguïté éventuelle du référentiel propre de la matière n’affecte donc pas le signe. En revanche $H'<0$ pour $r>15$, ce qui montre la violation extérieure de la condition d’énergie nulle radiale.

## 5. Pourquoi la réserve physique est essentielle

Dans cette classe statique, si l’on impose $\rho+p_r\ge0$ de l’orbite à l’infini, alors $H'\ge0$ sur cet intervalle et $H(r_{\rm ph})\le H(\infty)=1$. Ici $F(15)=4/15$. L’amplification nécessaire disparaît. La différence entre hypothèses locales et extérieures se voit aussi dans l’identité

$$
\int_{15}^{\infty}\frac{4\pi r(\rho+p_r)}{F}\,dr
=-\tfrac12\log(1+b).
$$

Comparer [Yang et Lü, équation (2.5)](https://arxiv.org/pdf/2001.00027#page=4), qui imposent des conditions d’énergie sur la région extérieure, et [Walia, Georgiev et Chan, équation (5)](https://arxiv.org/pdf/2607.11840#page=3), sur le rôle de la matière extérieure dans le rayon de l’ombre. Aucun modèle microscopique stable de cette matière effective n’est avancé.

## 6. Portée de la vérification

Le [certificat Lean](Peng.lean) vérifie la réduction explicite sur les réels. Il utilise les formules de Ricci ci-dessus comme définitions algébriques et les conditions du cône futur comme hypothèses du lemme de non-franchissement. Le [contrôle SymPy](check_geometry.py) reconstruit indépendamment Ricci à partir de la métrique et recalcule la géodésique et le tenseur d’Einstein en coordonnées entrantes. Le cadre différentiel global, l’interprétation du cône causal, l’infini conforme et l’identification de l’énoncé avec celui de Peng relèvent de la démonstration écrite. Une relecture scientifique indépendante reste nécessaire.
